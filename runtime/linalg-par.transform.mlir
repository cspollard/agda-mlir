// Parallel CPU schedule for the linalg ops that the emitter produces.
// Extends runtime/linalg.transform.mlir by tiling the outermost parallel
// dimension of contractions and convolutions into static-sized parallel
// chunks using `transform.structured.tile_using_forall` (lowered to
// OpenMP via --scf-forall-to-parallel --convert-scf-to-openmp), then
// applying the exact same register-tiling and outer-product FMA
// vectorization inside each chunk.
//
// Properties:
//   * Static shapes only: `multitile_sizes` + `split` precede
//     `tile_using_forall`, so every parallel chunk has a static extent
//     for arbitrary (including odd/prime) dimensions.
//   * Zero thread overhead for small ops: when the tiled parallel
//     dimension is at most the chunk target size (64 for matmul/dense),
//     `tile_using_forall` produces a 1-iteration `scf.forall` which
//     `--canonicalize` folds away before OpenMP lowering.
//   * Bit-exact reduction order: only `parallel` loops are distributed
//     across threads; every `reduction` loop stays sequential in its
//     original order, so no new floating-point deviation is introduced.
//   * Window scatters (`scatterᵃ`) are left untouched, as in
//     runtime/linalg.transform.mlir.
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

  // Register-tile a contraction (m, n, k): cut m, then n.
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

  // Parallel outer tiling of a contraction (m, n, k) into static chunks
  // of target size 64 along m (parallel dim 0), then register-tile each
  // chunk.  For m <= 64 this produces a 1-iteration scf.forall which
  // canonicalizes away to sequential code with zero OpenMP overhead.
  transform.named_sequence @par_mm_chunk(%x: !transform.any_op {transform.consumed},
                                         %cm: !transform.param<i64> {transform.readonly}) {
    %tiled, %forall = transform.structured.tile_using_forall %x tile_sizes [%cm, 0, 0]
      : (!transform.any_op, !transform.param<i64>) -> (!transform.any_op, !transform.any_op)
    transform.include @tile_mm failures(propagate) (%tiled) : (!transform.any_op) -> ()
    transform.yield
  }

  transform.named_sequence @par_tile_mm(%o: !transform.any_op {transform.consumed}) {
    %cl, %ch, %cs = transform.structured.multitile_sizes %o { target_size = 64, divisor = 1, dimension = 0 }
      : (!transform.any_op) -> !transform.param<i64>
    %sp = transform.structured.split %o after %cs { dimension = 0 } : !transform.any_op, !transform.param<i64>
    %pa, %pb = transform.split_handle %sp { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %pa : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @par_mm_chunk failures(propagate) (%x, %cl)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.foreach %pb : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @par_mm_chunk failures(propagate) (%x, %ch)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  // Convolutions (named conv_2d_nhwc_hwcf, loops n, oh, ow, oc, kh, kw, ic):
  transform.named_sequence @conv_ic(%x: !transform.any_op {transform.consumed},
                                    %tc: !transform.param<i64> {transform.readonly}) {
    %t, %l = transform.structured.tile_using_for %x tile_sizes [0, 0, 0, 0, 0, 0, %tc]
      : (!transform.any_op, !transform.param<i64>)
      -> (!transform.any_op, !transform.any_op)
    %d = transform.structured.decompose %t : (!transform.any_op) -> !transform.any_op
    transform.structured.vectorize %d : !transform.any_op
    transform.yield
  }

  transform.named_sequence @conv_leaf(%x: !transform.any_op {transform.consumed},
                                      %tw: !transform.param<i64> {transform.readonly},
                                      %toc: !transform.param<i64> {transform.readonly}) {
    %t, %l:6 = transform.structured.tile_using_for %x tile_sizes [1, 1, %tw, %toc, 1, 1]
      : (!transform.any_op, !transform.param<i64>, !transform.param<i64>)
      -> (!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)
    %il, %ih, %is = transform.structured.multitile_sizes %t { target_size = 8, divisor = 1, dimension = 6 }
      : (!transform.any_op) -> !transform.param<i64>
    %s = transform.structured.split %t after %is { dimension = 6 } : !transform.any_op, !transform.param<i64>
    %a, %b = transform.split_handle %s { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %a : !transform.any_op {
    ^bb0(%y: !transform.any_op):
      transform.include @conv_ic failures(propagate) (%y, %il)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.foreach %b : !transform.any_op {
    ^bb0(%y: !transform.any_op):
      transform.include @conv_ic failures(propagate) (%y, %ih)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  transform.named_sequence @conv_part(%p: !transform.any_op {transform.consumed},
                                      %tw: !transform.param<i64> {transform.readonly},
                                      %nl: !transform.param<i64> {transform.readonly},
                                      %nh: !transform.param<i64> {transform.readonly},
                                      %ns: !transform.param<i64> {transform.readonly}) {
    %s = transform.structured.split %p after %ns { dimension = 3 } : !transform.any_op, !transform.param<i64>
    %a, %b = transform.split_handle %s { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %a : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @conv_leaf failures(propagate) (%x, %tw, %nl)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %b : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @conv_leaf failures(propagate) (%x, %tw, %nh)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  transform.named_sequence @tile_conv(%o: !transform.any_op {transform.consumed}) {
    %ml, %mh, %ms = transform.structured.multitile_sizes %o { target_size = 8, divisor = 1, dimension = 2 }
      : (!transform.any_op) -> !transform.param<i64>
    %nl, %nh, %ns = transform.structured.multitile_sizes %o { target_size = 16, divisor = 1, dimension = 3 }
      : (!transform.any_op) -> !transform.param<i64>
    %sm = transform.structured.split %o after %ms { dimension = 2 } : !transform.any_op, !transform.param<i64>
    %ma, %mb = transform.split_handle %sm { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %ma : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @conv_part failures(propagate) (%x, %ml, %nl, %nh, %ns)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %mb : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @conv_part failures(propagate) (%x, %mh, %nl, %nh, %ns)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  // Parallel outer tiling of convolutions over batch (dim 0) in chunks of 16.
  transform.named_sequence @par_conv_chunk(%x: !transform.any_op {transform.consumed},
                                           %cn: !transform.param<i64> {transform.readonly}) {
    %tiled, %forall = transform.structured.tile_using_forall %x tile_sizes [%cn, 0, 0, 0, 0, 0, 0]
      : (!transform.any_op, !transform.param<i64>) -> (!transform.any_op, !transform.any_op)
    transform.include @tile_conv failures(propagate) (%tiled) : (!transform.any_op) -> ()
    transform.yield
  }

  transform.named_sequence @par_tile_conv(%o: !transform.any_op {transform.consumed}) {
    %cl, %ch, %cs = transform.structured.multitile_sizes %o { target_size = 16, divisor = 1, dimension = 0 }
      : (!transform.any_op) -> !transform.param<i64>
    %sp = transform.structured.split %o after %cs { dimension = 0 } : !transform.any_op, !transform.param<i64>
    %pa, %pb = transform.split_handle %sp { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %pa : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @par_conv_chunk failures(propagate) (%x, %cl)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.foreach %pb : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @par_conv_chunk failures(propagate) (%x, %ch)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  // Contractions with two parallel loops (m, n) and three reductions:
  transform.named_sequence @dense_leaf(%x: !transform.any_op {transform.consumed},
                                       %tm: !transform.param<i64> {transform.readonly},
                                       %tn: !transform.param<i64> {transform.readonly}) {
    %t, %l:5 = transform.structured.tile_using_for %x tile_sizes [%tm, %tn, 1, 1, 1]
      : (!transform.any_op, !transform.param<i64>, !transform.param<i64>)
      -> (!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)
    transform.structured.vectorize %t : !transform.any_op
    transform.yield
  }

  transform.named_sequence @dense_part(%p: !transform.any_op {transform.consumed},
                                       %tm: !transform.param<i64> {transform.readonly},
                                       %nl: !transform.param<i64> {transform.readonly},
                                       %nh: !transform.param<i64> {transform.readonly},
                                       %ns: !transform.param<i64> {transform.readonly}) {
    %s = transform.structured.split %p after %ns { dimension = 1 } : !transform.any_op, !transform.param<i64>
    %a, %b = transform.split_handle %s { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %a : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @dense_leaf failures(propagate) (%x, %tm, %nl)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %b : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @dense_leaf failures(propagate) (%x, %tm, %nh)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  transform.named_sequence @tile_dense(%o: !transform.any_op {transform.consumed}) {
    %ml, %mh, %ms = transform.structured.multitile_sizes %o { target_size = 4, divisor = 1, dimension = 0 }
      : (!transform.any_op) -> !transform.param<i64>
    %nl, %nh, %ns = transform.structured.multitile_sizes %o { target_size = 16, divisor = 1, dimension = 1 }
      : (!transform.any_op) -> !transform.param<i64>
    %sm = transform.structured.split %o after %ms { dimension = 0 } : !transform.any_op, !transform.param<i64>
    %ma, %mb = transform.split_handle %sm { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %ma : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @dense_part failures(propagate) (%x, %ml, %nl, %nh, %ns)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %mb : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @dense_part failures(propagate) (%x, %mh, %nl, %nh, %ns)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  transform.named_sequence @par_dense_chunk(%x: !transform.any_op {transform.consumed},
                                            %cm: !transform.param<i64> {transform.readonly}) {
    %tiled, %forall = transform.structured.tile_using_forall %x tile_sizes [%cm, 0, 0, 0, 0]
      : (!transform.any_op, !transform.param<i64>) -> (!transform.any_op, !transform.any_op)
    transform.include @tile_dense failures(propagate) (%tiled) : (!transform.any_op) -> ()
    transform.yield
  }

  transform.named_sequence @par_tile_dense(%o: !transform.any_op {transform.consumed}) {
    %cl, %ch, %cs = transform.structured.multitile_sizes %o { target_size = 64, divisor = 1, dimension = 0 }
      : (!transform.any_op) -> !transform.param<i64>
    %sp = transform.structured.split %o after %cs { dimension = 0 } : !transform.any_op, !transform.param<i64>
    %pa, %pb = transform.split_handle %sp { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %pa : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @par_dense_chunk failures(propagate) (%x, %cl)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.foreach %pb : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @par_dense_chunk failures(propagate) (%x, %ch)
        : (!transform.any_op, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  // Weight gradients of convolutions:
  transform.named_sequence @wg_leaf(%x: !transform.any_op {transform.consumed},
                                    %toc: !transform.param<i64> {transform.readonly},
                                    %tkh: !transform.param<i64> {transform.readonly},
                                    %tkw: !transform.param<i64> {transform.readonly}) {
    %t, %l:7 = transform.structured.tile_using_for %x tile_sizes [%toc, %tkh, %tkw, 1, 1, 1, 1]
      : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>)
      -> (!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)
    transform.apply_patterns to %l#0 {
      transform.apply_patterns.linalg.fold_unit_extent_dims_via_slices
    } : !transform.any_op
    transform.structured.vectorize %t : !transform.any_op
    transform.yield
  }

  transform.named_sequence @wg_kw(%p: !transform.any_op {transform.consumed},
                                  %toc: !transform.param<i64> {transform.readonly},
                                  %tkh: !transform.param<i64> {transform.readonly},
                                  %kl: !transform.param<i64> {transform.readonly},
                                  %kh: !transform.param<i64> {transform.readonly},
                                  %ks: !transform.param<i64> {transform.readonly}) {
    %s = transform.structured.split %p after %ks { dimension = 2 } : !transform.any_op, !transform.param<i64>
    %a, %b = transform.split_handle %s { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %a : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @wg_leaf failures(propagate) (%x, %toc, %tkh, %kl)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %b : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @wg_leaf failures(propagate) (%x, %toc, %tkh, %kh)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  transform.named_sequence @wg_kh(%p: !transform.any_op {transform.consumed},
                                  %toc: !transform.param<i64> {transform.readonly},
                                  %hl: !transform.param<i64> {transform.readonly},
                                  %hh: !transform.param<i64> {transform.readonly},
                                  %hs: !transform.param<i64> {transform.readonly}) {
    %kl, %kh, %ks = transform.structured.multitile_sizes %p { target_size = 3, divisor = 1, dimension = 2 }
      : (!transform.any_op) -> !transform.param<i64>
    %s = transform.structured.split %p after %hs { dimension = 1 } : !transform.any_op, !transform.param<i64>
    %a, %b = transform.split_handle %s { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %a : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @wg_kw failures(propagate) (%x, %toc, %hl, %kl, %kh, %ks)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %b : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @wg_kw failures(propagate) (%x, %toc, %hh, %kl, %kh, %ks)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

  transform.named_sequence @tile_wgrad(%o: !transform.any_op {transform.consumed}) {
    %ol, %oh, %os = transform.structured.multitile_sizes %o { target_size = 8, divisor = 1, dimension = 0 }
      : (!transform.any_op) -> !transform.param<i64>
    %hl, %hh, %hs = transform.structured.multitile_sizes %o { target_size = 3, divisor = 1, dimension = 1 }
      : (!transform.any_op) -> !transform.param<i64>
    %so = transform.structured.split %o after %os { dimension = 0 } : !transform.any_op, !transform.param<i64>
    %oa, %ob = transform.split_handle %so { fail_on_payload_too_small = false }
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op)
    transform.foreach %oa : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @wg_kh failures(propagate) (%x, %ol, %hl, %hh, %hs)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.foreach %ob : !transform.any_op {
    ^bb0(%x: !transform.any_op):
      transform.include @wg_kh failures(propagate) (%x, %oh, %hl, %hh, %hs)
        : (!transform.any_op, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>, !transform.param<i64>) -> ()
    }
    transform.yield
  }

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

  transform.named_sequence @__transform_main(%root: !transform.any_op {transform.readonly}) {
    %gen = transform.structured.match ops{["linalg.generic"]} in %root
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %gen : !transform.any_op {
    ^bb0(%op: !transform.any_op):
      transform.include @tag_out failures(suppress) (%op) : (!transform.any_op) -> ()
    }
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
      transform.include @par_tile_mm failures(suppress) (%op) : (!transform.any_op) -> ()
    }
    %cg = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>,
                                    #linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>],
                  "agda.out" = affine_map<(d0, d1, d2, d3, d4, d5, d6) -> (d0, d1, d2, d3)>} in %root
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %cg : !transform.any_op {
    ^bb0(%op: !transform.any_op):
      transform.sequence %op : !transform.any_op failures(suppress) {
      ^bb1(%o: !transform.any_op):
        %n = transform.structured.specialize %o : (!transform.any_op) -> !transform.any_op
        transform.include @par_tile_conv failures(propagate) (%n) : (!transform.any_op) -> ()
      }
    }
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
      transform.include @par_tile_dense failures(suppress) (%op) : (!transform.any_op) -> ()
    }
    %wg = transform.structured.match ops{["linalg.generic"]}
      attributes {iterator_types = [#linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>, #linalg.iterator_type<reduction>,
                                    #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>],
                  "agda.out" = affine_map<(d0, d1, d2, d3, d4, d5, d6) -> (d4, d5, d6, d3)>} in %root
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %wg : !transform.any_op {
    ^bb0(%op: !transform.any_op):
      transform.sequence %op : !transform.any_op failures(suppress) {
      ^bb1(%o: !transform.any_op):
        %wi = transform.structured.interchange %o iterator_interchange = [3, 4, 5, 6, 0, 1, 2] : (!transform.any_op) -> !transform.any_op
        transform.include @tile_wgrad failures(propagate) (%wi) : (!transform.any_op) -> ()
      }
    }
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
