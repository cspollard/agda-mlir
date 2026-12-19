# Notes for Claude sessions and agents

Read [docs/STYLE.md](docs/STYLE.md) before changing anything; its rules are binding. Read
[docs/PERFORMANCE.md](docs/PERFORMANCE.md) before touching the pipeline, the schedule or the
runtime. [README.md](README.md) lists the make targets; [PLAN.md](PLAN.md) holds the design,
the work log, and the IEEE deviation list (§1.8).

Key rules (details in STYLE.md):
- No `with` clauses, no `rewrite`, no instance arguments, no postulates.
  Every module is `--without-K --safe`, except `Driver.Main`.
- Type-checking stays within 4 GB of heap; every module checks in under 60 s
  (`make profile`). Measure small inputs first, and run large jobs one at a time.
- Proofs are over abstract scalars; never use Agda floats for reals. Record every new
  float deviation in PLAN.md §1.8 in the same change.
- Never edit `~/.agda/libraries` or the contents of `lib/agda-reals`. Lemmas that
  belong in agda-reals are staged in `src/Upstream/` and listed in
  [UPSTREAM.md](UPSTREAM.md) (`make upstream` checks the two agree).
- No downloads without the user's explicit permission.
- Commit only when the user asks, and only after the checklist in STYLE.md
  ("Before committing") passes.
- Leave alone any untracked files you did not create. Scratch files go in `build/scratch/`.
