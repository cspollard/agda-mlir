# Spike: forward mode through Σ_Body L

Historical scratch Agda for the initial CHAD linear-fibre spike.  Not part of
the build (outside `src/`, not in `Everything`); module names are
top-level, so check from the repository root with

    agda --library-file=build/libraries -i docs/spikes/ad-linear +RTS -M4G -RTS docs/spikes/ad-linear/Univ.agda

and likewise `BodyLCorrect.agda` (the theorem `D≡E`).  Stage 1 moves
this code to `src/` under proper module names.
