# Ilmanen (1995) · Local curvature and tangent flows

Tom Ilmanen, [*Singularities of Mean Curvature Flow of Surfaces*](https://arxiv.org/pdf/2601.21133v1#page=6), 1995 Preliminary Version, comparison copy arXiv:2601.21133v1. Page numbers refer to the printed text.

The [research outlook](../../roadmap/gmt-and-mcf.md#open-research-directions)
tracks follow-up questions about equation (10) and partial results.

## Corrected Theorem 3

Import `LeanGeometry.Geometry.Submanifold.CurvatureEstimate`.
Equation (10) on p. 6 bounds $(1-\varepsilon)$ times the integral of $\lVert A\rVert^2$ on the unit ball using the mean curvature energy, genus and area ratio on the larger ball. The printed definition of $D'$ below (10) uses $1\le s\le R$. [`AnnularLocalCurvatureEstimate`](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean) proves the estimate on this exact printed interval $[1, R]$ (`correctedLocalCurvatureEstimate_of_smoothImmersion_Icc`, `correctedLocalCurvatureEstimate_Icc`, `correctedLocalCurvatureEstimate_extended_Icc`), closing Open Question F1, and recovers the earlier $(0, R]$ interface via `correctedLocalCurvatureEstimate_of_smoothImmersion_via_Icc`. The earlier [area ratio](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L43-L46) takes the supremum of $\mu(F^{-1}(B_s(y)))/(\pi s^2)$ over $0\lt s\le R$ and is preserved for compatibility.

The proof retains the constants and component correction for **$0\lt \varepsilon\le 1$**.
The printed range $\varepsilon\gt 0$ fails on the flat open disk for $R=2$ and $\varepsilon=13$. See the [calculation and sign issue](../../docs/research-progress.md#ilmanen-1995--corrected-theorem-3).

The main result takes a $C^3$ immersion of a surface without boundary into an open ball of radius $R\gt 1$, proper as a map to that ball. The ambient space is any finite-dimensional real inner product space. The material surface may be empty. Induced area counts preimages. No flow equation is required.
The correction counts components of the **whole surface** meeting the unit ball. Twice the [capped genus](../../LeanGeometry/Ilmanen1995/CompactSurfaceGenus.lean#L188-L199) uses the supremum of the nonnegative part of $2c-b-\chi$ on compact $C^2$ subsurfaces with mod-2 Euler characteristic and $c$ components and $b$ boundary components. A general equivalence with gluing disks is outside this result.

| Declaration in `LeanGeometry.Ilmanen1995` | Scope |
| --- | --- |
| [`correctedLocalCurvatureEstimate_of_smoothImmersion_Icc`](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean) | Constructs the geometric data from the immersion using only the printed area-ratio interval $[1, R]$ (`materialImmersionAnnularAreaRatio`). |
| [`correctedLocalCurvatureEstimate_Icc`](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean) | Real-valued chart version using only `[1, R]` area control. |
| [`correctedLocalCurvatureEstimate_extended_Icc`](../../LeanGeometry/Ilmanen1995/AnnularLocalCurvatureEstimate.lean) | Extended chart version using only `[1, R]` area control. |
| [`correctedLocalCurvatureEstimate_of_smoothImmersion`](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean#L113) | Earlier `(0, R]` interface preserved for compatibility (also recovered via `correctedLocalCurvatureEstimate_of_smoothImmersion_via_Icc`). |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L43) | Real-valued chart version under finite bounds on energy, `(0, R]` area ratio and capped genus. |
| [`RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_extended`](../../LeanGeometry/Ilmanen1995/RelativeLocalCurvatureEstimate.lean#L91) | Extended `(0, R]` chart version. |

The [chart versions](../../LeanGeometry/Ilmanen1995/RelativeImmersedSurfaceSlice.lean#L27) require nonempty material because they supply inverse maps. Equation (9) is used on regular spherical cuts. The reviewed scope does not include a separate theorem for arbitrary compact immersions.
[PR #5](https://github.com/FilSid/LeanGeometry/pull/5) · [Empty surface and disk clients](../../test/LeanGeometryTests/IlmanenSmoothImmersion.lean#L126-L156) · [Direct module](../../LeanGeometry/Ilmanen1995/SmoothMaterialLocalCurvatureEstimate.lean)

## Dynamic roadmap and current task

Branch: `ilmanen/rework-theorems-1-2-4-r63` (forked from `upstream/main` at `9e547bf3`). Single upstream PR will be opened only after all four main theorems and R63 pass strict builds, independent client tests, root compatibility, transitive axiom audits, independent `pro` (`carbon-high`) source review, and `scripts/check_contribution.py --base upstream/main`.

### Current task and critical path

- **Current task**: Coordinate Track A (conformal puncture filling via Gulliver [G2]) and Track B (disk recognition and Theorem 1(iii) excised slice diffeomorphism) through completion while the fresh `pro` (`carbon-high`) independent source reviewer records its pre-exposure expectation from the PDF.
- **Critical path**:
  1. `GulliverRemovablePuncture.lean` → `HarmonicAnnularEnds.lean` → `ConformalPunctureFilling.lean` (Track A)
  2. `SmoothCircleDiskExtension.lean` (built) → `SmoothRiemannianDiskRecognition.lean` → `ExcisedSliceDiffeomorphism.lean` (Track B)
  3. `Theorem1BranchedShrinker.lean` + `MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean` + `test/LeanGeometryTests/IlmanenTheorem1.lean` + `IlmanenRootCompat.lean`
  4. Full CI, transitive axiom audits, `pro` (`carbon-high`) source review Steps 2–3, final `check_contribution.py --base upstream/main`, single PR.
- **Active blockers**:
  - Track A: remaining local tactic/typeclass errors in `GulliverRemovablePuncture.lean` (starting line 2204); `HarmonicAnnularEnds.lean` and `ConformalPunctureFilling.lean` pending.
  - Track B: 5 local tactic/typeclass errors in `SmoothRiemannianDiskRecognition.lean` (lines 1599–2034) plus Poisson/Morse/gradient-flow completion; `ExcisedSliceDiffeomorphism.lean` pending.
- **Next Lean propositions to verify**:
  - `LeanGeometry.Ilmanen1995.gulliver_removable_puncture` (Track A)
  - `LeanGeometry.Ilmanen1995.exists_smooth_collared_disk_diffeomorph` (Track B)
  - `LeanGeometry.Ilmanen1995.theorem1_slicewise_proper_flow_branched_shrinker` (Milestone 4B)

### Coverage table

| Result | Source passage | Public import | Key declaration(s) | Status | Reviewer | Remaining gap |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 3 (eq. (10)) | pp. 6, 8–11 (`0 < ε ≤ 1`, printed `D'` on `[1, R]`) | `Geometry.Submanifold.CurvatureEstimate` | `correctedLocalCurvatureEstimate_of_smoothImmersion_Icc`, `correctedLocalCurvatureEstimate_of_smoothImmersion` | Done (Milestone 5B: printed `[1, R]` area ratio, F1 closed!) | Pending Step 2–3 (`pro`) | Final root-compat & doc sync (`ε > 1` fails on flat open disk at `R = 2, ε = 13`) |
| Theorem 4 (eq. (11)) | pp. 6, 11 | `MeanCurvatureFlow.IntegralCurvature` | `unrestricted_integral_curvature_of_slicewise_proper_flow`, `local_integral_curvature_of_slicewise_proper_flow` | Done (`3595ed3e`) | Pending Step 2–3 (`pro`) | Final root-compat & doc sync |
| R63 local smooth unit-component graphs | pp. 22–23 | `MeanCurvatureFlow.TangentFlow.UnitComponents` | `HasIntegralGaussianBlowup.unit_component_smooth_graphs`, `quantitativeGraph_of_unitSmoothShrinkerGraphAt` | Done (`e1adf84b`; sharp local 3D `C_hess / (2 * r₀)` estimate) | Pending Step 2–3 (`pro`) | Uniform-scale eq. (23) not claimed |
| Theorem 2 (3D embedded smoothness) | pp. 4, 27–28 | `MeanCurvatureFlow.TangentFlow.EmbeddedSmoothness` | `theorem2_compact_embedded_tangent_flow_smooth`, `theorem2_noncompact_embedded_tangent_flow_smooth`, `theorem2_slicewise_proper_embedded_tangent_flow_smooth` (+ prescribed weak-limit companions) | Done (`9b72b99a`) | Pending Step 2–3 (`pro`) | Noncompact uses explicit pre-singular control (`hData` or `hSep`); final root-compat & doc sync |
| Theorem 1 (eq. (5), (i)–(iii)) | pp. 3–4, 20–27, Lemma 12 & [G2] | `MeanCurvatureFlow.TangentFlow.BranchedShrinker` (planned) | `branchedConcentrationThreshold`, `unconditional_theorem1_punctureFilling`, `unconditional_materialTwiceCappedGenus_punctureFilling_le` | Partial (`d9384718`, `985f7bd1`); Track A & B in progress | Pending Step 2–3 (`pro`) | Conformal filling across punctures, eq. (5) everywhere on `X`, branch-locus predicates, Theorem 1(iii) `Y_k` diffeomorphisms, final assembly & tests |

### Completed milestone commits

- `3595ed3e`: Theorem 4 unrestricted `ℝ≥0∞`/`EReal` and local finite-genus real Bochner estimates.
- `e1adf84b`: R63 unit-component smooth shrinker graphs, sharp local 3D graph bounds, and coincident tangent-plane test.
- `d9384718`: Uniform `ε(D)` concentration threshold, regular shrinker atlas, Lemma 12 PDE bridge, and 3D embedded regular locus.
- `985f7bd1`: All 51 descriptive-named end-regularity and genus-transfer modules (`14,065` jobs, 0 warnings, standard axioms only).
- `9b72b99a`: Theorem 2 (`NoncompactEmbeddedPreservation`, `Theorem2EmbeddedSmoothness`, `EmbeddedSmoothness`) and independent tests (`IlmanenTheorem2`, `17,647` decls clean).
- Milestone 5B (this commit): Theorem 3 on the printed `[1, R]` area-ratio interval (`AnnularLocalCurvatureEstimate`, `IlmanenAnnularCurvatureEstimate`), closing Open Question F1.

## Partial results toward Theorem 1 and completed Theorems 2 and 4

- **Local sheets.** Import `LeanGeometry.MeanCurvatureFlow.TangentFlow.UnitComponents`.
  Outside concentration, a [local decomposition](../../LeanGeometry/Ilmanen1995/GaussianUnitComponents.lean#L44-L62) counts unit-density components through a point, including coincident labels, and [`UnitComponentSmoothGraphs`](../../LeanGeometry/Ilmanen1995/UnitComponentSmoothGraphs.lean) equips every individual unit-density component limit with local $C^\infty$ self-shrinker graphs solving equation (5) and evolving self-similarly for negative times (`HasUnitSmoothShrinkerGraphAt`, `HasLocalUnitComponents.smooth_graph`, `HasLocalUnitComponents.smooth_center_graph`, `HasIntegralGaussianBlowup.unit_component_smooth_graphs`).
  The [further subsequence](../../test/LeanGeometryTests/IlmanenUnitComponents.lean#L23-L62) can depend on the ball. [Crossing and coincident planes](../../test/LeanGeometryTests/IlmanenCrossing.lean) verify distinct unique strong tangent planes at a transverse crossing and a shared unique strong tangent plane on coincident double sheets.
  The [prescribed weak limit clients](../../test/LeanGeometryTests/IlmanenUnitComponentGraphs.lean) keep the given weak limit $\nu$ in both the local decomposition and the smooth-graph conclusion. [`QuantitativeComponentGraphs`](../../LeanGeometry/Ilmanen1995/QuantitativeComponentGraphs.lean) supplies a local classical 3D tangent-frame shrinker graph estimate with the sharp quadratic Taylor bound `C_hess / (2 * r₀)`; unlike equation (23), its radius $\rho$ is chosen from the patch's own $C^2$ bound without a uniform lower bound decaying with $\varepsilon$, and it gives inclusion of the graph in the support rather than set equality inside $B_{\sigma s}(p)$. Identifying the local labels with fibers of a single proper conformal branched immersion remains part of the work on Theorem 1 (Track A in progress).
- **Embedded flows (Theorem 2).** Import `LeanGeometry.MeanCurvatureFlow.TangentFlow.EmbeddedSmoothness`. In ambient dimension 3 (`Module.finrank ℝ E = 3`), under the standing finite twice-capped genus (`materialTwiceCappedGenus ∞ univ ≤ G`) and initial quadratic area-ratio (`≤ D * π * q ^ 2`) assumptions, [`Theorem2EmbeddedSmoothness`](../../LeanGeometry/Ilmanen1995/Theorem2EmbeddedSmoothness.lean) proves global `C^∞` embeddedness of `(ν s).support` at all negative times `s < 0` (`IsSmoothEmbeddedShrinkerAt`, with self-similar scaling `ν s = dilateAreaMeasure (√(-s)) (ν (-1))`) across three regimes and their prescribed weak-limit (`IsWeakAreaBlowupAt`) companions preserving the caller's given `ν`:
  1. slicewise-proper, slicewise-embedded flows (`theorem2_slicewise_proper_embedded_tangent_flow_smooth`);
  2. compact initially embedded flows (`theorem2_compact_embedded_tangent_flow_smooth`, via `compact_mcf_preserves_embeddedness`);
  3. noncompact initially embedded flows with pre-singular control on compact time intervals `[0, T₁] ⊂ [0, T)` (`theorem2_noncompact_embedded_tangent_flow_smooth` via bounded velocity and initial properness, and `theorem2_noncompact_embedded_tangent_flow_smooth_of_separation_at_infinity` via uniform separation at infinity and spacetime properness; [`NoncompactEmbeddedPreservation`](../../LeanGeometry/Ilmanen1995/NoncompactEmbeddedPreservation.lean)).
  Theorem 2 makes no claim of multiplicity one or smooth convergence of the rescaled flows. See [independent client tests](../../test/LeanGeometryTests/IlmanenTheorem2.lean).
- **Space-time curvature (Theorem 4).** Import `LeanGeometry.MeanCurvatureFlow.IntegralCurvature` (in addition to the earlier finite-genus [cylinder estimate](../../LeanGeometry/Ilmanen1995/SlicewiseIntegralCurvature.lean#L44-L66)). For smooth flows proper on each slice under centered initial area control, [`UnrestrictedIntegralCurvature`](../../LeanGeometry/Ilmanen1995/UnrestrictedIntegralCurvature.lean) proves the strong ($\varepsilon = 0$) `ℝ≥0∞` and all-$\varepsilon\gt 0$ `EReal` forms of (11) with no global genus restriction (including cylinders starting at zero and ending at the terminal time; when global twice-capped genus is `⊤`, the right-hand side evaluates to `⊤`), plus the global area-ratio (6) specialization. For a finite real Bochner integral with `IntervalIntegrable` on $B_r(y)\times[t-r^2,t)$ (even when global genus is infinite), `local_integral_curvature_of_slicewise_proper_flow` assumes one uniform finite doubled-ball genus bound on $B_{2r}(y)\times[t-r^2,t)$. See [client tests](../../test/LeanGeometryTests/IlmanenTheorem4.lean) and [earlier slicewise tests](../../test/LeanGeometryTests/IlmanenSlicewise.lean#L65-L85).

See the [roadmap](../../roadmap/README.md) and [GMT/MCF roadmap](../../roadmap/gmt-and-mcf.md) for ongoing research.

## Shared foundations

These results keep their names in `LeanGeometry.Ilmanen1995`. Each original
import still exports the declarations moved from it. Use the subject paths
below to avoid loading the paper proofs.

| Original modules under `Ilmanen1995` | Subject modules and preserved scope |
| --- | --- |
| [MaterialSecondFundamental](../../LeanGeometry/Ilmanen1995/MaterialSecondFundamental.lean) | [SecondDerivative](../../LeanGeometry/Analysis/Calculus/SecondDerivative.lean) gives `fderiv₂_chart_comp` for real normed spaces. |
| [VectorFirstVariation](../../LeanGeometry/Ilmanen1995/VectorFirstVariation.lean) | [MeanCurvature](../../LeanGeometry/Geometry/Submanifold/MeanCurvature.lean) takes the full normal trace. [Chart](../../LeanGeometry/Geometry/Submanifold/Variation/Chart.lean) gives divergence, cutoff variation, density regularity and evolution with arbitrary velocity. [ChartArea](../../LeanGeometry/MeanCurvatureFlow/ChartArea.lean) specializes to velocity equal to the mean curvature vector. |
| [SurfaceVarifold](../../LeanGeometry/Ilmanen1995/SurfaceVarifold.lean), [LowDefectSurfaceSlice](../../LeanGeometry/Ilmanen1995/LowDefectSurfaceSlice.lean) | [Surface](../../LeanGeometry/GMT/Varifold/Surface.lean) gives two-plane projections, normal displacement and material mass with multiplicity. |
| [MaterialVarifoldFirstVariation](../../LeanGeometry/Ilmanen1995/MaterialVarifoldFirstVariation.lean), [WeakVarifoldFirstVariation](../../LeanGeometry/Ilmanen1995/WeakVarifoldFirstVariation.lean), [StaticShrinkerSpatialTangents](../../LeanGeometry/Ilmanen1995/StaticShrinkerSpatialTangents.lean) | [SurfaceVariation](../../LeanGeometry/GMT/Varifold/SurfaceVariation.lean) defines the projection trace and first variation. Stationarity tests every compactly supported C¹ ambient vector field. |
| [IntegralSurfaceVarifold](../../LeanGeometry/Ilmanen1995/IntegralSurfaceVarifold.lean), [StrongTangentOfLowDefect](../../LeanGeometry/Ilmanen1995/StrongTangentOfLowDefect.lean), [StrongTangentProjectionPatches](../../LeanGeometry/Ilmanen1995/StrongTangentProjectionPatches.lean) | [Surface tangency](../../LeanGeometry/GMT/Rectifiable/Surface.lean) distinguishes the relative cone condition with two-sided density bounds from control of all secants. [IntegralSurface](../../LeanGeometry/GMT/Varifold/IntegralSurface.lean) uses the former. [SurfacePatches](../../LeanGeometry/GMT/Rectifiable/SurfacePatches.lean) uses the latter to construct a countable Lipschitz cover. |
| [BrakkeTestSlope](../../LeanGeometry/Ilmanen1995/BrakkeTestSlope.lean) | [SquaredCutoff](../../LeanGeometry/MeanCurvatureFlow/Brakke/SquaredCutoff.lean) proves the pointwise bound even at cutoff zeros. The integrated bound assumes the derivative formula. |

Compare the [old](../../test/LeanGeometryTests/IlmanenChartLegacy.lean) and
[new](../../test/LeanGeometryTests/ChartFoundations.lean) chart clients,
the [old](../../test/LeanGeometryTests/IlmanenFoundations.lean) and
[new](../../test/LeanGeometryTests/SurfaceFoundations.lean) surface clients,
and the [root import](../../test/LeanGeometryTests/GeometryRoot.lean).
