// Schedule for the emitted matmul (64x256x256 cache tiles, 4x16 register
// tiles: 16 NEON accumulators, no spills): tile the generic in @matmul into
// register-sized blocks, vectorize each block (vector.contract), and
// lower contractions to outer products (FMAs).  A schedule changes how
// linalg runs, never what it computes.
module attributes {transform.with_named_sequence} {
  transform.named_sequence @__transform_main(%root: !transform.any_op {transform.readonly}) {
    %f = transform.structured.match ops{["func.func"]} attributes {sym_name = "matmul"} in %root
      : (!transform.any_op) -> !transform.any_op
    %g = transform.structured.match ops{["linalg.generic"]} in %f
      : (!transform.any_op) -> !transform.any_op
    // Cache tile, then register tile.
    %c, %c0, %c1, %c2 = transform.structured.tile_using_for %g tile_sizes [64, 256, 256]
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)
    %t, %l0, %l1, %l2 = transform.structured.tile_using_for %c tile_sizes [4, 16, 1]
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)
    %z = transform.structured.match ops{["linalg.fill"]} in %f
      : (!transform.any_op) -> !transform.any_op
    %zt, %zl0, %zl1 = transform.structured.tile_using_for %z tile_sizes [4, 16]
      : (!transform.any_op) -> (!transform.any_op, !transform.any_op, !transform.any_op)
    %v = transform.structured.vectorize_children_and_apply_patterns %f
      : (!transform.any_op) -> !transform.any_op
    transform.apply_patterns to %v {
      transform.apply_patterns.vector.lower_contraction lowering_strategy = "outerproduct"
      transform.apply_patterns.vector.lower_outerproduct
      transform.apply_patterns.canonicalization
    } : !transform.any_op
    // Keep each accumulator tile in registers across the reduction loop.
    %loops = transform.structured.match ops{["scf.for"]} in %v
      : (!transform.any_op) -> !transform.any_op
    transform.foreach %loops : !transform.any_op {
    ^bb0(%loop: !transform.any_op):
      transform.loop.hoist_loop_invariant_subsets %loop : !transform.any_op
    }
    transform.yield
  }
}
