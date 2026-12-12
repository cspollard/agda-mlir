// Schedule for the linalg ops that the emitter produces (single core).
// Applied to tensors, after elementwise fusion and before bufferization
// (see LINALG_PIPELINE in the Makefile).  A schedule changes how linalg
// runs, never what it computes: tiling and vectorization keep the
// order of every reduction, so only the compiler's use of fused
// multiply-adds (opt/llc, see test/cc.sh) can change a result, in the
// last bit of a float.
//
// What it does, by structure rather than by name:
//   * every linalg.generic with three loops, one of them a reduction
//     (a contraction: matmul, its transposes, the matmuls in reverse-mode
//     AD) is brought to the loop order (m, n, k) = (parallel, parallel,
//     reduction) and cut into register tiles of about 4 x 16 (m x n) and 1
//     (k); each tile is vectorized and its accumulator is kept in
//     registers across the k loop;
//   * everything else (pointwise maps, reductions, convolutions,
//     fills) is left to LLVM's loop vectorizer.
//
// Tile extents come from `multitile_sizes`, which cuts a dimension into
// a part of `lo`-sized tiles and a part of `hi`-sized tiles, so every
// tile has a static shape for any extent (10 classes: one 4 x 10 tile).
// An empty part drops out.  Any op the schedule cannot handle is left
// as it was (failures(suppress)); the result is still correct.
module attributes {transform.with_named_sequence} {

  // One tile: tile to (tm, tn, 1) register tiles and vectorize.
  transform.named_sequence @tile_leaf(%x: !transform.any_op {transform.consumed},
                                      %tm: !transform.param<i64> {transform.readonly},
                                      %tn: !transform.param<i64> {transform.readonly}) {
    %t, %l0, %l1, %l2 = transform.structured.tile_using_for %x tile_sizes [%tm, %tn, 1]
      : (!transform.any_op, !transform.param<i64>, !transform.param<i64>)
      -> (!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)
    transform.structured.vectorize %t : !transform.any_op
    transform.yield
  }

  // Cut the n loop at %ns into parts of %nl- and %nh-sized tiles.
  transform.named_sequence @tile_part(%p: !transform.any_op {transform.consumed},
                                      %tm: !transform.param<i64> {transform.readonly},
                                      %nl: !transform.param<i64> {transform.readonly},
                                      %nh: !transform.param<i64> {transform.readonly},
                                      %ns: !transform.param<i64> {transform.readonly}) {
    %s = transform.structured.split %p after %ns { dimension = 1 } : !transform.any_op, !transform.param<i64>
    %a, %b = transform.split_handle %s { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %a : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @tile_leaf failures(propagate) (%x, %tm, %nl)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %b : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @tile_leaf failures(propagate) (%x, %tm, %nh)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  // A contraction with loops (m, n, k): cut m, then n.
  transform.named_sequence @tile_mm(%o: !transform.any_op {transform.consumed}) {
    %ml, %mh, %ms = transform.structured.multitile_sizes %o { target_size = 4, divisor = 1, dimension = 0 }
      : (!transform.any_op) -> !transform.param<i64>
    %nl, %nh, %ns = transform.structured.multitile_sizes %o { target_size = 16, divisor = 1, dimension = 1 }
      : (!transform.any_op) -> !transform.param<i64>
    %sm = transform.structured.split %o after %ms { dimension = 0 } : !transform.any_op, !transform.param<i64>
    %ma, %mb = transform.split_handle %sm { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %ma : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @tile_part failures(propagate) (%x, %ml, %nl, %nh, %ns)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %mb : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @tile_part failures(propagate) (%x, %mh, %nl, %nh, %ns)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  transform.named_sequence @__transform_main(%root: !transform.any_op {transform.readonly}) {
    // The three places the one reduction loop can take: (m, n, k) as is,
    // (k, m, n) -> interchange to (m, n, k), and (m, k, n) likewise.
    %g = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>]} in %root
      : (!transform.any_op) -> !transform.any_op
    %h = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<reduction>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>]} in %root
      : (!transform.any_op) -> !transform.any_op
    %hi = transform.structured.interchange %h iterator_interchange = [2, 1, 0] : (!transform.any_op) -> !transform.any_op
    %p = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>, #linalg.iterator_type<parallel>]} in %root
      : (!transform.any_op) -> !transform.any_op
    %pi = transform.structured.interchange %p iterator_interchange = [0, 2, 1] : (!transform.any_op) -> !transform.any_op
    %all = transform.merge_handles %g, %hi, %pi : !transform.any_op
    transform.foreach %all : !transform.any_op {
    ^bb0(%op: !transform.any_op):
      transform.include @tile_mm failures(suppress) (%op) : (!transform.any_op) -> ()
    }
    // Contractions to FMAs (outer products); keep each accumulator tile in
    // registers across the k loop.
    transform.apply_patterns to %root {
      transform.apply_patterns.vector.lower_contraction lowering_strategy = "outerproduct"
      transform.apply_patterns.vector.lower_outerproduct
      transform.apply_patterns.canonicalization
    } : !transform.any_op
    %loops = transform.structured.match ops{["scf.for"]} in %root
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %loops : !transform.any_op {
    ^bb0(%loop: !transform.any_op):
      transform.loop.hoist_loop_invariant_subsets %loop : !transform.any_op
    }
    transform.yield
  }
}
