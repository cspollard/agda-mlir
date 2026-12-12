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
//   * every generic with loops (p, p, p, p, r, r, r) (a 2-d convolution in
//     NHWC / HWCF layout) is specialized to linalg.conv_2d_nhwc_hwcf and
//     cut into 1 x 1 x tw x toc output tiles (about 8 x 16) with kh and kw
//     as sequential loops, the in-channel loop inside kw cut into chunks
//     of at most 8 (code size independent of the channel count), then
//     decomposed to a 1-d convolution and vectorized (outer-product
//     FMAs, accumulators in registers);
//   * every generic with loops (p, p, r, r, r) (a dense layer reading a
//     4-d tensor) gets (4 x 16) x 1 x 1 x 1 register tiles, the
//     reduction loops sequential in their original order;
//   * every generic with loops (r, r, r, p, p, p, p) whose output map is
//     (d4, d5, d6, d3) (the weight gradient of a convolution: reduction
//     over batch and output pixels, parallel over output channel and
//     kernel position) is interchanged to (oc, kh, kw, ic, n, oh, ow),
//     tiled (8 x 3 x 3 x 1) x 1 x 1 x 1 over (oc, kh, kw, ic) with the
//     three reductions sequential in their original order, its unit
//     extents folded away (the vectorizer cannot read the d1 + d4 input
//     maps otherwise) and vectorized, accumulators in registers;
//   * everything else (pointwise maps, other reductions such as pooling,
//     fills) is left to LLVM's loop vectorizer.
//
// Which ops a rule takes is decided by their iterator types and by the
// affine map of their output, which must be a plain projection (a
// permutation of some of the loops).  An op whose output is indexed
// through a window (d1 * 2 + d4: the scatterᵃ ops that reverse-mode AD
// emits for convolutions and pools) matches no rule and is left as it is.
// `transform.match.structured.init` ignores its map attributes in this
// LLVM, so the map is read as a parameter (`init %op[0] : -> affine_map`),
// recorded on the op as the attribute "agda.out" (`transform.annotate`;
// it stays on the tensor ops and goes away when they become loops), and matched
// by `transform.structured.match ... attributes {"agda.out" = ...}`.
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

  // Convolutions (named conv_2d_nhwc_hwcf, loops n, oh, ow, oc, kh, kw, ic):
  // one tile = a 1 x 1 x tw x toc block of the output, with kh and kw
  // as sequential loops (so the accumulator stays in registers across
  // them).  The in-channel loop is cut, inside the kw loop, into chunks
  // of at most 8 (@conv_ic): a part of `lo`-sized and a part of
  // `hi`-sized chunks, taken in increasing ic order, each chunk
  // vectorized with the output tile as its accumulator.  The reduction
  // order is therefore still that of the original loops (kh, kw, ic),
  // and the vector code has a fixed size whatever the channel count.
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

  // Contractions with two parallel loops (m, n) and three reductions
  // (the dense layer after a convolution, reading a 4-d tensor): (tm, tn)
  // register tiles, the three reduction loops sequential in their own
  // order, so each tile accumulates in registers over all of them.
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

  // Weight gradients of convolutions (loops n, oh, ow reduction, then
  // oc, kh, kw, ic parallel; the input is read at (oh + kh, ow + kw)):
  // interchanged to (oc, kh, kw, ic, n, oh, ow) (every output element
  // still sums over (n, oh, ow) in its original order), one tile = a
  // toc x tkh x tkw x 1 block of the output kept in registers across
  // the reduction loops, which run one point at a time.  A reduction
  // point of extent one makes the read at (oh + kh, ow + kw) a plain
  // window read of the input, which `fold_unit_extent_dims_via_slices`
  // exposes to the vectorizer (it cannot vectorize the sum of two loop
  // indices).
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

  // The loops are (oc, kh, kw, ic, n, oh, ow); cut oc, then kh, then kw.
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

  // The output map of an op, as a parameter.  A rule applies only to ops
  // whose output is indexed by a plain projection of the loops (the
  // permutations of its parallel loops, listed under each rule below):
  // the output map of a window scatter (`scatterᵃ`) has terms like
  // d1 * 2 + d4, so no rule applies to it and it lowers as plain linalg.
  // (`transform.match.structured.init` with {permutation} or
  // {projected_permutation} checks nothing in this LLVM, and its
  // affine_map result is the only way to read the map.  The map is
  // recorded on the op as the attribute "agda.out", which
  // `transform.structured.match` then compares exactly.)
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
    // The three places the one reduction loop can take: (m, n, k) as is,
    // (k, m, n) -> interchange to (m, n, k), and (m, k, n) likewise; the
    // output is (m, n) or (n, m).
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
      transform.include @tile_mm failures(suppress) (%op) : (!transform.any_op) -> ()
    }
    // Convolutions (output n, oh, ow, oc): specialize to the named op,
    // then tile as above.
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
        transform.include @tile_conv failures(propagate) (%n) : (!transform.any_op) -> ()
      }
    }
    // Two parallel loops, three reductions; the output is (m, n) or (n, m).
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
      transform.include @tile_dense failures(suppress) (%op) : (!transform.any_op) -> ()
    }
    // Weight gradients of convolutions: loops (n, oh, ow, oc, kh, kw, ic),
    // output (kh, kw, ic, oc); interchange to (oc, kh, kw, ic, n, oh, ow),
    // then tile.  Last, so that the convolution rule above never sees the
    // interchanged op.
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
