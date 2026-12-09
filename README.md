# Lean formalization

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









# Verification of the SDP V3 manuscript

The manuscript is [An Exact PSD Cost-Rank Threshold and a Sharp SDP-Range Curvature Bound for Elliptope Factorizations](paper/sharp_psd_v3_revised.pdf). [Paper.lean](lean/Paper.lean) imports the manuscript interface. [PaperAudit.lean](lean/PaperAudit.lean) reports the transitive axiom dependencies of its 86 declarations. The table uses the manuscript numbering and LaTeX labels.

## Correspondence

| Paper | Lean declarations in `SDPFormal.Paper` | Representation |
|---|---|---|
| §1.3, §3.4, `thm:diagonal-rank` | `paper_diagonal_rank_minimum`, `paper_diagonal_rank_invariance` | `Paper11.psdDiagonalRank` is the attained minimum of the natural-number ranks of the PSD diagonal representatives |
| Theorem 1.1, `thm:diagonal-rank` | `paper_diagonal_rank_threshold`, `paper_diagonal_rank_sharpness`, `paper_diagonal_rank_bounds` | Exactness for arbitrary symmetric costs when `r₊ ≤ k`, unperturbed examples of rank `r₊ = k + 1`, and bounds on `r₊` for PSD costs with a second-order critical point below the SDP value |
| Theorem 1.2, `thm:range-curvature` | `paper_sdp_range_curvature`, `paper_full_hessian_bound` | SDP-range shortfall under the full Hessian upper bound for arbitrary symmetric costs and every feasible factor |
| §2.2, `eq:hess2` | `paper_hess`, `paper_sphere_derivatives` | Pairing with the projected half-Hessian, and twice `hessForm` as the second derivative along feasible row great circles |
| §1.1, `eq:sdp` and §4.3 | `paper_sdp_attainment`, `paper_lower_sdp_attainment` | Both elliptope endpoints are attained |
| §2.3, `eq:dual` and §4.3 | `paper_upper_sdp_duality`, `paper_lower_sdp_duality`, `paper_lower_lagrangian`, `paper_dual_function_feasible`, `paper_dual_function_infeasible`, `paper_elliptope_strict_feasibility` | Lagrangian derivation, strict feasibility, and attained diagonal dual bounds at both endpoints |
| §3.4 and §4.3, shift identities | `paper_upper_sdp_shift`, `paper_lower_sdp_shift`, `paper_factor_value_shift`, `paper_gradient_shift`, `paper_hessian_shift` | A diagonal subtraction translates both extrema and the factor value by the same constant, with equality of the gradient and Hessian operators |
| Lemma 3.1, `lem:zerorow` | `paper_nonpositive_multiplier` | The row vanishes and symmetry gives the column |
| Lemma 3.2, `lem:positive` | `paper_positive_multiplier` | Range inclusion in coordinate form and quadratic-form PSD of the slack |
| Lemma 3.3, `lem:null` | `paper_null_direction` | The null-vector argument also works on the masked factor |
| Proposition 3.4, `prop:slack` | `paper_dual_slack` | Quadratic-form PSD of the multiplier slack, including the masking step |
| Theorem 3.5, `thm:rank` | `paper_cost_rank_threshold`, `paper_rank_escape` | Exactness for a PSD cost of rank at most the factor width, and the positive-curvature alternative |
| Lemma 4.1, `lem:center` | `paper_center_projector_psd`, `paper_center_schur` | Quadratic-form PSD criterion and a Gram factor of the PSD test matrix |
| Theorem 4.2, `thm:curv` | `paper_curvature_guarantee` | Curvature bound for a PSD cost at every feasible `τ`-concave point |
| Corollary 4.3, `cor:cert` | `paper_certificate`, `paper_noisy_certificate` | PSD cost value inequalities and the certified-error variant |
| §4.2, `eq:shift` | `paper_diagonal_shift` | Refined bound after a feasible PSD-preserving diagonal shift |
| Corollaries 4.4–4.5, `cor:psd-range` and `cor:range-cert` | `paper_psd_range_bound`, `paper_range_certificate`, `paper_feasible_lower_certificate`, `paper_range_certificate_binary`, `paper_range_certificate_shift` | PSD specialization, computable certificate for symmetric costs, binary upper bound, and covariance of the certificate with its lower input |
| Lemma 5.1, `lem:frame` | `paper_moment_frame` | Explicit size and first through fourth moments as finite sums |
| §5.1, after `lem:frame` | `paper_repeat_frame`, `paper_repeat_third`, `paper_repeat_fourth` | Row repetition preserves the frame and moment conditions |
| Lemma 5.2, `lem:values` | `paper_Qa_psd`, `paper_Qa_rank`, `paper_Qa_stationary`, `paper_Qa_multiplier`, `paper_Qa_value`, `paper_Qa_sdp`, `paper_Qa_unique` | PSD in quadratic form for the symmetric cost, rank, stationarity, multiplier, values and uniqueness |
| Lemma 5.3, `lem:frameid` | `paper_frame_identity` | Pairing with the projected curvature operator, with the average terms in the operator definition |
| Proposition 5.4, `prop:spec` | `paper_spectrum`, `paper_hessian_blocks`, `paper_hessian_charpoly` | Orthogonal blocks and characteristic polynomial, including coincident eigenvalues |
| Proposition 5.4, `eq:spectrum` | `paper_dim_C`, `paper_dim_R`, `paper_dim_A`, `paper_Z_orthogonal`, `paper_dim_Z` | Dimensions of the tangent-field blocks and the direct kernel model of the complement |
| Proposition 5.4, quotient count in the proof | `paper_dim_Z_quotient` | The same count computed independently as a quotient dimension |
| Theorem 5.5, `thm:strict` | `paper_strict_maxima`, `paper_frame_nonglobal`, `paper_curvature_equality` | Strictness, two ratios, a better feasible point, and the attained curvature bound, including the endpoint at `τ = 0` |
| Corollary 5.6, `cor:sharp` | `paper_coefficient_sharpness`, `paper_sharp_witness` | Necessary conditions on uniform coefficients and equality witnesses for every `τ ≥ 0` |
| Corollary 5.7, `cor:range-sharpness` | `paper_range_equality`, `paper_range_coefficients`, `paper_paired_signs`, `paper_paired_signs_centered`, `paper_paired_signs_orthogonal`, `paper_paired_signs_kernel`, `paper_paired_lower_value` | Opposite signs on row copies produce a zero-cost feasible rank-one matrix. The witness attains the exact Hessian upper edge and equality for every `τ ≥ 0`. The range coefficient is sharp and the curvature coefficient is sharp at range coefficient `1/k` |
| §6.1, perturbation in the proof of `thm:highrank` | `paper_perturbation_margin`, `paper_perturbation`, `paper_perturbation_strict` | Attainment of the transverse maximum on a nonempty unit slice, and stability and strict local maximality under `2 * ε < μ` when `B * Y = 0` and `I - B` is PSD |
| Theorem 6.1, `thm:highrank` | `paper_high_rank`, `paper_high_rank_fixed_family`, `paper_all_ones_rank` | All five conclusions, with the rank-one optimizer and a better feasible factor. The fixed family has the manuscript's perturbation conditions |
| Theorem 6.2, `thm:infimum` | `paper_infimum`, `paper_fixed_dimension_approximation` | Infimum over the full class and approximation with the frame, projection and row count fixed |
| §§7.1–7.2 | `paper_gram_distance`, `paper_matching_cost_rank`, `paper_matching_cost_exactness`, `paper_diagonal_rank_scaling`, `paper_gap_positive_curvature`, `paper_scaling_curvature` | Gram separation, the paired block example above the uniform cutoff, and the positive-curvature alternative and scaling argument |

## Conventions and scope

- `hessForm` is the curvature form \(h_Q\). The full Riemannian Hessian quadratic form has twice that value. The operator theorem for the spectrum uses the full normalization. `TauConcave` uses \(\tau/2\) with `hessForm`.
- `Paper11.valCut` and `Paper11.valSDP` are the suprema of the sign and elliptope objective sets. `Paper11.valLowerSDP q = -valSDP (-q)` is the attained lower elliptope endpoint. The dual attainment proof in Lean appends a zero column to an optimal Gram factor and applies the Hessian null-direction test. The coordinate stationarity predicate is combined with zero concavity for second-order criticality.
- `Paper11.strictMaximum` uses the finite-product distance on entries. This distance and the Frobenius norm induce the same topology. Strictness is measured modulo right multiplication by an orthogonal matrix. In Theorems 6.1 and 6.2, nonglobality has an explicit higher-value feasible factor.
- The orthogonal complement in Proposition 5.4 is modeled by the kernel of the tangent moment map. The kernel characterization gives the geometric correspondence directly. The quotient count records the same dimension separately.
- The perturbation is `B₀ = Σ_l u_l u_lᵀ` for an orthonormal family of `m = c - 1` vectors. `rankOneSum_projection` proves idempotence and PSD of both `B₀` and `I - B₀`. The construction chooses the family orthogonal to `e` and the columns of `Y` and uses `B₀ * Y = 0` for stability. `frameTransverseMargin_eq_paper` identifies the spectral gap used in Lean with `eq:mu` in the full-Hessian normalization. `paper_high_rank` uses `ε = 0` when `c = 1` and a positive step below both `a - 1` and `μ / 2` when `c ≥ 2`.
- The interface covers the mathematical results proved in the manuscript. The manuscript-to-Lean translation is recorded by this table. Related-work attributions and open questions are part of the prose.

## Reproduce

Use Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, as pinned in the [toolchain file](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json). The [README](README.md) gives setup and reproduction commands.

```text
lake build Paper PaperAudit
```

The expected audit lists 86 entries, each with axiom dependencies contained in `[propext, Classical.choice, Quot.sound]`. [AUDIT_LOG.txt](lean/AUDIT_LOG.txt) records the build result and the axiom output for this revision.

