// Upstream MLIR GPU schedule for the linalg ops that the emitter produces.
//
// Two named transform sequences:
//   * @gpu_tile (pre-bufferization):
//     Matches dense contractions (3D matmul/grad-matmul, 5D dense) and
//     convolutions (excluding window scatters via the "agda.out" affine
//     map tag), interchanges reduction loops innermost, and tiles two
//     parallel dimensions into 16x16 GPU thread blocks via
//     `transform.structured.tile_using_forall` with `#gpu.block<y/x>`
//     and `#gpu.thread<y/x>` mappings.
//   * @gpu_map (post-bufferization, after --convert-linalg-to-loops):
//     Maps each `scf.forall` carrying `#gpu.block` mapping into a
//     `gpu.launch` region and maps nested `#gpu.thread` `scf.forall`
//     loops to `block_dims = [16, 16, 1]`.  Also handles standalone
//     1D `scf.forall` loops emitted by Agda's `parFor` combinator.
//
// Properties:
//   * Bit-exact reduction order: only `parallel` loops are mapped to
//     GPU blocks and threads; `reduction` loops stay sequential per
//     thread, matching the CPU oracle and `PLAN.md` §1.8.
//   * Safe on arbitrary static shapes: partial tiles at boundaries are
//     guarded automatically by `tile_using_forall` + `map_nested_forall_to_threads`.
//   * Window scatters (`scatterᵃ`) are left untouched.
module attributes {transform.with_named_sequence} {

  transform.named_sequence @out_map(%op: !transform.any_op {transform.readonly}) -> (!transform.affine_map) {
    %m = transform.match.structured failures(propagate) %op : (!transform.any_op) -> (!transform.affine_map) {
    ^bb0(%arg: !transform.any_op):
      %m = transform.match.structured.init %arg[0] : (!transform.any_op) -> !transform.affine_map
      transform.match.structured.yield %m : !transform.affine_map
    }
    transform.yield %m : !transform.affine_map
  }

  transform.named_sequence @tag_out(%op: !transform.any_op {transform.readonly}) {
    %m = transform.include @out_map failures(propagate) (%op) : (!transform.any_op) -> (!transform.affine_map)
    transform.annotate %op "agda.out" = %m : !transform.any_op, !transform.affine_map
    transform.yield
  }

  // Tile a 3D contraction (parallel, parallel, reduction) to 16x16 GPU blocks & threads.
  transform.named_sequence @gpu_tile_mm(%op: !transform.any_op {transform.consumed}) {
    %b, %fb = transform.structured.tile_using_forall %op tile_sizes [16, 16, 0]
      ( mapping = [#gpu.block<y>, #gpu.block<x>] )
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    %t, %ft = transform.structured.tile_using_forall %b tile_sizes [1, 1, 0]
      ( mapping = [#gpu.thread<y>, #gpu.thread<x>] )
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.yield
  }

  // Tile a 5D contraction (parallel, parallel, red, red, red) to 16x16 GPU blocks & threads.
  transform.named_sequence @gpu_tile_dense(%op: !transform.any_op {transform.consumed}) {
    %b, %fb = transform.structured.tile_using_forall %op tile_sizes [16, 16, 0, 0, 0]
      ( mapping = [#gpu.block<y>, #gpu.block<x>] )
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    %t, %ft = transform.structured.tile_using_forall %b tile_sizes [1, 1, 0, 0, 0]
      ( mapping = [#gpu.thread<y>, #gpu.thread<x>] )
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.yield
  }

  transform.named_sequence @gpu_tile(%root: !transform.any_op {transform.readonly}) {
    %gen = transform.structured.match ops{["linalg.generic"]} in %root
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %gen : !transform.any_op {
    ^bb0(%op: !transform.any_op):
      transform.include @tag_out failures(suppress) (%op) : (!transform.any_op) -> ()
    }

    // 3D contractions (forward matmul and reverse-mode dA / dB).
    %g1 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>],
                  "agda.out" = affine_map<(d0, d1, d2) -> (d0, d1)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %g2 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>],
                  "agda.out" = affine_map<(d0, d1, d2) -> (d1, d0)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %h1 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<reduction>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>],
                  "agda.out" = affine_map<(d0, d1, d2) -> (d1, d2)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %h2 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<reduction>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>],
                  "agda.out" = affine_map<(d0, d1, d2) -> (d2, d1)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %h = transform.merge_handles %h1, %h2 : !transform.any_op
    %hi = transform.structured.interchange %h iterator_interchange = [2, 1, 0] : (!transform.any_op) -> !transform.any_op
    %p1 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>, #linalg.iterator_type<parallel>],
                  "agda.out" = affine_map<(d0, d1, d2) -> (d0, d2)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %p2 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>, #linalg.iterator_type<parallel>],
                  "agda.out" = affine_map<(d0, d1, d2) -> (d2, d0)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %p = transform.merge_handles %p1, %p2 : !transform.any_op
    %pi = transform.structured.interchange %p iterator_interchange = [0, 2, 1] : (!transform.any_op) -> !transform.any_op
    %all = transform.merge_handles %g1, %g2, %hi, %pi : !transform.any_op
    transform.foreach %all : !transform.any_op {
    ^bb0(%op: !transform.any_op):
      transform.include @gpu_tile_mm failures(suppress) (%op) : (!transform.any_op) -> ()
    }

    // 5D dense contractions.
    %d1 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>,
                                    #linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>],
                  "agda.out" = affine_map<(d0, d1, d2, d3, d4) -> (d0, d1)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %d2 = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>,
                                    #linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>],
                  "agda.out" = affine_map<(d0, d1, d2, d3, d4) -> (d1, d0)>} in %root
      : (!transform.any_op) -> !transform.any_op
    %dg = transform.merge_handles %d1, %d2 : !transform.any_op
    transform.foreach %dg : !transform.any_op {
    ^bb0(%op: !transform.any_op):
      transform.include @gpu_tile_dense failures(suppress) (%op) : (!transform.any_op) -> ()
    }

    transform.yield
  }

  transform.named_sequence @gpu_map(%root: !transform.any_op {transform.readonly}) {
    %foralls = transform.structured.match ops{["scf.forall"]}
      attributes {mapping = [#gpu.block<y>, #gpu.block<x>]} in %root
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %foralls : !transform.any_op {
    ^bb0(%fa: !transform.any_op):
      transform.sequence %fa : !transform.any_op failures(suppress) {
      ^bb1(%op: !transform.any_op):
        %l = transform.gpu.map_forall_to_blocks %op generate_gpu_launch
          : (!transform.any_op) -> !transform.any_op
        transform.gpu.map_nested_forall_to_threads %l block_dims = [16, 16, 1]
          : (!transform.any_op) -> !transform.any_op
      }
    }
    // Also map 1D block-mapped scf.forall (e.g. from Agda's parFor).
    %foralls1d = transform.structured.match ops{["scf.forall"]}
      attributes {mapping = [#gpu.block<x>]} in %root
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %foralls1d : !transform.any_op {
    ^bb0(%fa: !transform.any_op):
      transform.sequence %fa : !transform.any_op failures(suppress) {
      ^bb1(%op: !transform.any_op):
        %l = transform.gpu.map_forall_to_blocks %op generate_gpu_launch
          : (!transform.any_op) -> !transform.any_op
      }
    }
    transform.yield
  }
}
