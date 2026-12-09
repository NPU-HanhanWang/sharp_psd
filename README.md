# SDP V3 Lean formalization

Lean 4 development for the elliptope Burer–Monteiro exactness threshold, the SDP-range curvature bound, and their sharpness results.

The project pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

With elan installed, run:

```sh
lake exe cache get
lake build
lake build Paper PaperAudit Verify11 Audit11.Research Audit11.Cube.CubeSpectralCounts Audit11.Cube.CubeWalshSpectrum
lake env lean FullKernelAudit.lean
```

`Paper.lean` imports the manuscript-facing declarations. `Paper/MainResults.lean` gives the main theorem interfaces. `PaperAudit.lean` lists the declarations and their axiom dependencies.
