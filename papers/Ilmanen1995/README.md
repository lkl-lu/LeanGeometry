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

Branch: `ilmanen/rework-theorems-1-2-4-r63` (forked from `upstream/main` at `9e547bf3`; historical branch `origin/ilmanen/r63-unit-component-graphs` at `0ac62b1c` and upstream [PR #29](https://github.com/FilSid/LeanGeometry/pull/29) remain untouched). **Status: PAUSED AT STAGED MILESTONE (2026-12-29, batch 2)** — Track A (conformal uniformization & global puncture-filling branched shrinker), Smooth Riemannian Disk Recognition, and `Type 0` manifold shrinking are all verified, axiom-clean, registered, and pushed; zero unverified drafts remain in the repository. No PR is opened yet, and all claims remain **unfrozen** pending final `Model: "pro"` (`carbon-high`) independent source review Steps 2–3 and author confirmation.

### Current task and critical path

- **Current task**: Paused cleanly before starting `ExcisedSliceDiffeomorphism.lean` and final Theorem 1 assembly (`Theorem1BranchedShrinker.lean`).
  - **Track A (COMPLETE & PUSHED)**: `GulliverRemovablePuncture.lean` (`2173b63d`), `HarmonicAnnularEnds.lean` (`bb3ef1e1` + 15 `@[expose]` helpers `596496dc`), `ConformalAnnularEnds.lean` (`7a2c3b68`, 7,836 lines, `254` decls clean), `ConformalPunctureFilling.lean` (`0085b5d8`, 1,187 lines, `48` decls clean — exports `IsBranchPoint`, `branchLocus`, `IsLocallySmoothImageAt`, `IsFalseBranchPoint`, `IsTrueBranchPoint`, `isFalseBranchPoint_complexSq_zero`, `exists_conformal_punctureFilling_branched_shrinker`). Subagent `ebb6ea33…` idle.
  - **Disk Recognition (COMPLETE & PUSHED)**: `SmoothCircleDiskExtension.lean` (`2173b63d`), `SmoothRiemannianDiskDouble.lean` (`2173b63d` + `doublePlaneToE2` rename `bb3ef1e1`), `SmoothRiemannianDiskRecognition.lean` (`b9186f23`), `SmoothRiemannianDiskFlow.lean` (`f02fb81b`, 5,884 lines, `225` decls clean), `SmoothRiemannianDiskCollar.lean` (`970b47fc`, 2,832 lines, `218` decls clean — exports `CollaredRegion.exists_diffeomorph_ball_complex_agreeing_on_outerCollar` and `CollaredRegion.exists_diffeomorph_ball_plane_agreeing_on_outerCollar`). Subagent `606536e4…` idle (`ExcisedSliceDiffeomorphism.lean` NOT started).
  - **Universe Shrinking (COMPLETE & PUSHED)**: `SecondCountableManifoldShrink.lean` (`596496dc`, 757 lines, `402` decls clean with rebuilt `HarmonicAnnularEnds`).
  - **Independent Source Reviewer** (`d1df3bc0…`, `Model: "pro"` / `carbon-high`): untouched and idle until Phase 4; Step 1 expectation locked (`independent_source_expectation_pro.md`, SHA-256 `927a7e419d9bbe88b3339cac4d0906e948358b229a786d2ceae5a614d245f6c5`).
- **Critical path (on resumption)**:
  1. Write & verify `LeanGeometry/Ilmanen1995/ExcisedSliceDiffeomorphism.lean` (6-step blueprint in `scratch/track_b_handoff_notes.md`, instantiating `CollaredRegion M` on excised regular-ball slices `Ȳ_k : CompactSmoothSubsurface M ∞` and applying `CollaredRegion.exists_diffeomorph_ball_plane_agreeing_on_outerCollar` + radial end stretch to obtain `Y_k ≃ₘ⟮IP, IP⟯ ↥(D_atlas.atlas.immersion ⁻¹' (ball 0 (R_seq k) \ Q))`).
  2. Assemble `LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean` + public topic wrapper `LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean` (register in `LeanGeometry.lean`, **never** in `LeanGeometry/MeanCurvatureFlow.lean`) + `test/LeanGeometryTests/IlmanenTheorem1.lean` + `test/LeanGeometryTests/IlmanenRootCompat.lean`.
  3. Final doc sync (`roadmap/README.md`, `docs/knowledge-map.md`), remote GitHub Actions CI cold root builds (`.github/workflows/lean.yml` triggers on `pull_request` and `push` to `main`), `Model: "pro"` independent source review Steps 2–3, `python3 scripts/check_contribution.py --base upstream/main`, and open **one single PR** to `FilSid/LeanGeometry:main`.
- **Active blockers**:
  - None mathematical on completed modules; remaining unstarted proofs are `ExcisedSliceDiffeomorphism.lean` and the final Theorem 1 assembly wiring.
- **Next Lean propositions to write & verify on resumption**:
  - `LeanGeometry.Ilmanen1995.exists_excised_slice_diffeomorphisms` (`ExcisedSliceDiffeomorphism.lean`)
  - `LeanGeometry.Ilmanen1995.theorem1_blowup_branched_shrinker` (`Theorem1BranchedShrinker.lean`)
  - `LeanGeometry.Ilmanen1995.theorem1_convergent_zoom_branched_shrinker` (`Theorem1BranchedShrinker.lean`)
  - `LeanGeometry.Ilmanen1995.theorem1_prescribed_weak_blowup_branched_shrinker` (`Theorem1BranchedShrinker.lean`)
  - `LeanGeometry.Ilmanen1995.theorem1_slicewise_proper_flow_branched_shrinker` (`Theorem1BranchedShrinker.lean`)

### Coverage table

| Result | Source passage | Public import | Key declaration(s) | Status | Reviewer | Remaining gap |
| --- | --- | --- | --- | --- | --- | --- |
| Theorem 3 (eq. (10)) | pp. 6, 8–11 (`0 < ε ≤ 1`, printed `D'` on `[1, R]`) | `Geometry.Submanifold.CurvatureEstimate` | `correctedLocalCurvatureEstimate_of_smoothImmersion_Icc`, `correctedLocalCurvatureEstimate_of_smoothImmersion` | Verified (`0ac4f51c`; F1 closed on `[1, R]`; warm tests & joint axioms green) | Step 1 locked; Steps 2–3 pending (`pro`) | Remote root CI + doc/errata review (`ε > 1` fails at `R = 2, ε = 13`) |
| Theorem 4 (eq. (11)) | pp. 6, 11 | `MeanCurvatureFlow.IntegralCurvature` | `unrestricted_integral_curvature_of_slicewise_proper_flow`, `local_integral_curvature_of_slicewise_proper_flow` | Verified (`3595ed3e`; warm tests & joint axioms green) | Step 1 locked; Steps 2–3 pending (`pro`) | Remote root CI (`ε = 0` strong form + doubled-ball finite-genus real Bochner form) |
| R63 local smooth unit-component graphs | pp. 22–23 | `MeanCurvatureFlow.TangentFlow.UnitComponents` | `HasIntegralGaussianBlowup.unit_component_smooth_graphs`, `quantitativeGraph_of_unitSmoothShrinkerGraphAt` | Verified (`e1adf84b`; sharp local 3D `C_hess / (2 * r₀)`; warm tests & joint axioms green) | Step 1 locked; Steps 2–3 pending (`pro`) | Uniform-scale eq. (23) not claimed; remote root CI |
| Theorem 2 (3D embedded smoothness) | pp. 4, 27–28 | `MeanCurvatureFlow.TangentFlow.EmbeddedSmoothness` | `theorem2_compact_embedded_tangent_flow_smooth`, `theorem2_noncompact_embedded_tangent_flow_smooth`, `theorem2_slicewise_proper_embedded_tangent_flow_smooth` (+ prescribed weak-limit companions) | Verified (`9b72b99a`; warm tests & joint axioms green) | Step 1 locked; Steps 2–3 pending (`pro`) | Noncompact uses explicit pre-singular control (`hData` or `hSep`); remote root CI |
| Theorem 1 (eq. (5), (i)–(iii)) | pp. 3–4, 20–27, Lemma 12 & [G2] | `MeanCurvatureFlow.TangentFlow.BranchedShrinker` (planned) | `branchedConcentrationThreshold`, `gulliver_removable_puncture`, `exists_conformal_punctured_disc_ends`, `exists_conformal_punctureFilling_branched_shrinker`, `IsFalseBranchPoint`, `isFalseBranchPoint_complexSq_zero`, `CollaredRegion.exists_diffeomorph_ball_plane_agreeing_on_outerCollar`, `exists_type0_smooth_surface_equiv`, `unconditional_materialTwiceCappedGenus_punctureFilling_le` | Track A, Disk Recognition & Universe Shrinking verified (`d9384718`, `985f7bd1`, `2173b63d`, `b9186f23`, `bb3ef1e1`, `596496dc`, `f02fb81b`, `7a2c3b68`, `0085b5d8`, `970b47fc`, `IlmanenTheorem1Foundations`) | Step 1 locked; Steps 2–3 pending (`pro`) | `ExcisedSliceDiffeomorphism.lean`, final `Theorem1BranchedShrinker.lean` + `BranchedShrinker.lean` + `IlmanenTheorem1.lean` + `IlmanenRootCompat.lean` |

### Completed milestone commits

- `3595ed3e`: Theorem 4 unrestricted `ℝ≥0∞`/`EReal` and local finite-genus real Bochner estimates.
- `e1adf84b`: R63 unit-component smooth shrinker graphs, sharp local 3D graph bounds, and coincident tangent-plane test.
- `d9384718`: Uniform `ε(D)` concentration threshold, regular shrinker atlas, Lemma 12 PDE bridge, and 3D embedded regular locus.
- `985f7bd1`: All 51 descriptive-named end-regularity and genus-transfer modules (`14,065` jobs, 0 warnings, standard axioms only).
- `9b72b99a`: Theorem 2 (`NoncompactEmbeddedPreservation`, `Theorem2EmbeddedSmoothness`, `EmbeddedSmoothness`) and independent tests (`IlmanenTheorem2`).
- `0ac4f51c`: Theorem 3 on the printed `[1, R]` area-ratio interval (`AnnularLocalCurvatureEstimate`, `IlmanenAnnularCurvatureEstimate`), closing Open Question F1 (54 declarations clean).
- `2173b63d`: Verified Theorem 1 prerequisites: `GulliverRemovablePuncture` (292 decls), `SmoothCircleDiskExtension` (49 decls), `SmoothRiemannianDiskDouble` (296 decls).
- `b9186f23`: Verified `SmoothRiemannianDiskRecognition` (Steps A–C2, 214 decls).
- `bb3ef1e1`: Registered all 5 Theorem 1 foundation modules in `LeanGeometry/Ilmanen1995.lean`, added `HarmonicAnnularEnds` (Secs 1–5b, 329 decls, 32 `public` declarations), renamed `planeToE2` → `doublePlaneToE2` in `SmoothRiemannianDiskDouble`, and added `#print axioms` entries in `test/independent/IlmanenFlowAxioms.lean`.
- `4197ab13`: Batch 1 pause commit (`IlmanenTheorem1Foundations`, `test/LeanGeometryTests.lean`, docs).
- `596496dc`: Exposed 15 helpers in `HarmonicAnnularEnds` and added verified `SecondCountableManifoldShrink` (757 lines; `402` decls clean with rebuilt `HarmonicAnnularEnds`).
- `f02fb81b`: Verified `SmoothRiemannianDiskFlow` (5,884 lines, `11,180` jobs, 0 warnings, `225` decls clean; retired `SmoothRiemannianDiskFlow_draft.lean`).
- `7a2c3b68`: Verified `ConformalAnnularEnds` (7,836 lines, `13,319` jobs, 0 warnings, `254` decls clean).
- `0085b5d8`: Verified `ConformalPunctureFilling` (1,187 lines, `13,511` jobs, 0 warnings, `48` decls clean — completing Track A across 21,999 lines).
- `970b47fc`: Verified `SmoothRiemannianDiskCollar` (2,832 lines, `11,182` jobs, 0 warnings, `218` decls clean — completing Disk Recognition).
- Final batch 2 pause commit (tests & docs): expanded `IlmanenTheorem1Foundations` (14 explicit target-type `example`s + 40 `assert_no_sorry`), expanded `IlmanenFlowAxioms` (+16 `#print axioms`), updated `papers/Ilmanen1995/README.md`, `roadmap/gmt-and-mcf.md`, and `docs/research-progress.md`.

### Staged milestone handoff (2026-12-29)

1. **Verified at batch 2 pause (warm incremental, zero local cold root builds)**:
   - All **37 warm targets** passed `lake build --wfail` (`14,927` jobs, 0 warnings, 0 errors): `LeanGeometry.Ilmanen1995`, all 4 public topic wrappers (`CurvatureEstimate`, `IntegralCurvature`, `UnitComponents`, `EmbeddedSmoothness`), all 21 non-root `Ilmanen*` tests (including expanded `IlmanenTheorem1Foundations` with 14 explicit target-type `example`s and 40 `assert_no_sorry` checks), and all 11 non-root affected topic callers (`MCFBasicOnly`, `SurfaceFoundations`, `VarifoldTopicOnly`, `SurfaceProjection`, `BrakkeShrinker`, `RectifiableCompat`, `VarifoldSurface`, `GrassmannianCompat`, `SubmanifoldVariation`, `ToolchainMigration`, `ChartFoundations`).
   - `python3 scripts/check_imports.py`: `1,911` library modules and `357` test modules clean.
   - `python3 scripts/check_dependency_lock.py`: `leanprover/lean4:v4.36.0` with 15 locked Lake packages; no pinned files modified (`git diff --exit-code` clean).
   - Isolated `lake env python3 scripts/check_knowledge_map.py` on the 4 built public topic wrappers: `6` topic entries through `4` built imports clean.
   - Warm `test/independent/IlmanenFlowAxioms.lean` (replacing `import LeanGeometry` with `LeanGeometry.Ilmanen1995` + the 4 public topic wrappers): **`19,699` declarations (`12,649` private) in `1,049` modules**, strictly `[Quot.sound, Classical.choice, propext]`.
   - Joint transitive axiom audit across all `LeanGeometry.*` modules transitively imported by `LeanGeometry.Ilmanen1995` + all 4 public topic wrappers: **`19,969` declarations (`12,730` private) in `1,072` modules**, strictly `[Quot.sound, Classical.choice, propext]`, `Bad: #[]`.
   - **Zero unverified drafts or untracked files** remain in the repository.
2. **Unresolved mathematical problems & remaining bridges**:
   - **`ExcisedSliceDiffeomorphism.lean` (not started)**: follow the 6-step blueprint in `scratch/track_b_handoff_notes.md` — choose regular radii `R_seq k` and base radii `r_base k q`, select `j_seq k = D_atlas.diag m_k` via the multi-chart normal-lift pipeline (`AtlasGenusUnconditionalBound.lean:1100–2742`), avoid seam balls via `exists_avoiding_finset_intervals`, equip `Ȳ_k` with `CompactSmoothSubsurface M ∞` via `exists_compactSmoothSubsurface_of_isCompact_regular_sublevel`, instantiate `CollaredRegion M` on interior bad seam pockets and apply `CollaredRegion.exists_diffeomorph_ball_plane_agreeing_on_outerCollar`, and radially stretch punctured ends to obtain `Nonempty (Diffeomorph IP IP ↥Y_k ↥(D_atlas.atlas.immersion ⁻¹' (ball 0 (R_seq k) \ Q)) ∞)`.
   - **Final Theorem 1 assembly**: create `LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean`, public topic wrapper `LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean` (registered in `LeanGeometry.lean`, **never** in `LeanGeometry/MeanCurvatureFlow.lean`), `test/LeanGeometryTests/IlmanenTheorem1.lean`, and `test/LeanGeometryTests/IlmanenRootCompat.lean`. Bind `D`-only `branchedConcentrationThreshold D` and `branchedConcentrationCountConstant D`, shrink `M` to `M₀ : Type` via `SecondCountableManifoldShrink`, compose `ExcisedSliceDiffeomorphism` with `exists_conformal_punctureFilling_branched_shrinker`'s open-subset `Diffeomorph IP IP` bridge onto `θ_map ⁻¹' (ball 0 (R_seq k) \ Q)`, and link `unconditional_materialTwiceCappedGenus_punctureFilling_le` for the **exact same** `(Q, X, cX, pX, θ_map)` across all 4 endpoints (`theorem1_blowup_branched_shrinker`, `theorem1_convergent_zoom_branched_shrinker` with `StrictMono j_seq` into supplied `k` preserving caller's `ν`, `theorem1_prescribed_weak_blowup_branched_shrinker` preserving caller's `ν`, and `theorem1_slicewise_proper_flow_branched_shrinker`).
   - **Documented source errata & scope notes (for final `pro` review)**:
     - Theorem 3 eq. (10): `0 < ε ≤ 1` (fails on flat open disk at `R = 2, ε = 13`); printed `[1, R]` area-ratio interval proved (`0ac4f51c`).
     - Theorem 1(ii) p. 21: printed `θ²(ν, x) = lim_{r→0} ν(B_r(x))` omits `1/(π r²)`.
     - Theorem 1(iii) p. 21: printed `t_k → 1` is a typo for `t_k → -1`.
     - §4 Step 2 pp. 22–23: printed `Q = {σ(p) ≥ ε_3}` should use `ε_3²`; missing `π` in density bounds; `C(n,k)` typo for `C(n,D)`; eq. (23) typo `r sup |Du|²` for `r sup |D²u|` and `γ_1 = 1/(8n(n-3))` for `1/(8n(2n-3))`.
     - Theorem 4 eq. (11): `ε = 0` strong `ℝ≥0∞` form is strictly stronger than printed eq. (11); local doubled-ball finite-genus real Bochner form handles infinite global genus.
     - R63 `QuantitativeComponentGraphs`: local classical 3D graph estimate with sharp `C_hess / (2 * r₀)`; does not claim uniform-scale eq. (23).
     - Theorem 2 noncompact regime: requires explicit pre-singular control (`hData` or `hSep`).
     - Branch locus: `θ_map '' branchLocus θ_map ⊆ Q` (not `= Q`).
3. **Attempted routes & technical lessons**:
   - **Modular splits**: Splitting `SmoothRiemannianDiskDouble` → `SmoothRiemannianDiskRecognition` → `SmoothRiemannianDiskFlow` (5,884 lines) → `SmoothRiemannianDiskCollar` (2,832 lines) and keeping `HarmonicAnnularEnds` (7,183 lines) separate from `ConformalAnnularEnds` (7,836 lines) → `ConformalPunctureFilling` (1,187 lines) eliminated single-command 480–540s timeouts and kept incremental `.olean` builds fast.
   - **Module visibility without rebuilding upstream chains**: `@[expose]` on 15 small helpers in `HarmonicAnnularEnds.lean` unblocked `ConformalAnnularEnds.lean`, and `import all LeanGeometry.Ilmanen1995.PunctureRemovalSubsurfacePush` in `SecondCountableManifoldShrink.lean` (matching `PunctureRemovalSubsurfaceHomology.lean:4`) exposed `ambientBoundary` without rebuilding 30+ downstream modules.
   - **`-DautoImplicit=false` parity**: `lakefile.toml` sets `autoImplicit = false`, whereas bare `lake env lean` defaults to `true`; always pass `-DautoImplicit=false -DwarningAsError=true` to single-file checks.
   - **Import-boundary rule**: `scripts/check_imports.py` forbids `LeanGeometry/MeanCurvatureFlow.lean` from importing `LeanGeometry.Ilmanen1995.*`; register `BranchedShrinker` and `EmbeddedSmoothness` only in `LeanGeometry.lean`.
   - **Avoid local cold builds**: Root `LeanGeometry` pulls in 737 unbuilt KAWA and `GMT.QValued.*` `.olean`s; push to remote CI rather than running cold root builds locally.
4. **External handoff & review artifact locations** (outside the repository under `<conversation-artifacts>/scratch/`, i.e. `/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/09db1a8b-3593-4610-9a5b-f21907d813c9/scratch/`):
   - `track_a_handoff_notes.md` (SHA-256 `fa1958ed8f736b415c75a4a49605cbd7fd27da7230c3bbcf809944df4314b5d8`) — complete Track A verification summary & public APIs.
   - `track_b_handoff_notes.md` (SHA-256 `45086e145f4cf9473bf055113a6ceb6b9e42f80d7cc0ec8fcbc47a1982a0017e`) — complete Disk Recognition APIs & 6-step blueprint for `ExcisedSliceDiffeomorphism.lean`.
   - `independent_source_expectation_pro.md` (SHA-256 `927a7e419d9bbe88b3339cac4d0906e948358b229a786d2ceae5a614d245f6c5`) — locked `Model: "pro"` Step 1 pre-exposure expectation from PDF; idle reviewer subagent `d1df3bc0d622556a4003da2d1748d5af`.
   - Note: obsolete `SmoothRiemannianDiskFlow_draft.lean` was retired after both `SmoothRiemannianDiskFlow.lean` and `SmoothRiemannianDiskCollar.lean` passed `lake build --wfail` and transitive axiom audits.
5. **Pending verifications (deferred to remote CI / final milestone)**:
   - Cold root builds: `+LeanGeometry`, `+LeanGeometryTests`, and the 10 root-importing test files (`IlmanenFlow`, `Root`, `GeometryRoot`, `PaperLibSmoke`, `PaperLibEndpoints`, `PaperLibOptIn`, `OpenGAOptIn`, `QValued`, `QValuedIntegration`, `QValuedInterval`), plus future `IlmanenRootCompat.lean` and `IlmanenTheorem1.lean`.
   - Note on `.github/workflows/lean.yml`: CI triggers on `pull_request` and `push` to `main` (not feature-branch pushes). Trigger cold root builds remotely via a PR/CI run rather than locally.
   - Full root scripts: `PAPER_RETIREMENT=false bash scripts/ci_project.sh .`, `lake env lean -DwarningAsError=true --run test/independent/LibraryAxioms.lean`, full `lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean`, full unfiltered `lake env python3 scripts/check_knowledge_map.py`.
   - Independent `Model: "pro"` (`carbon-high`) source review Steps 2–3 (verify `independent_source_expectation_pro.md` SHA-256 before exposing candidate `HEAD` hash).
   - `python3 scripts/check_contribution.py --base upstream/main` (required before opening the single upstream PR).
6. **Concrete resumption entry point**:
   1. Read root `AGENTS.md`, this `#dynamic-roadmap-and-current-task` section, `scratch/track_a_handoff_notes.md`, and `scratch/track_b_handoff_notes.md`.
   2. Implement `LeanGeometry/Ilmanen1995/ExcisedSliceDiffeomorphism.lean` following the 6-step blueprint in `scratch/track_b_handoff_notes.md`, verify with `lake env lean -DwarningAsError=true -DautoImplicit=false`, build `--wfail`, and audit axioms.
   3. Assemble `LeanGeometry/Ilmanen1995/Theorem1BranchedShrinker.lean`, `LeanGeometry/MeanCurvatureFlow/TangentFlow/BranchedShrinker.lean` (register in `LeanGeometry.lean`, **not** `MeanCurvatureFlow.lean`), `test/LeanGeometryTests/IlmanenTheorem1.lean`, and `test/LeanGeometryTests/IlmanenRootCompat.lean` (plus `test/LeanGeometryTests.lean` and `test/independent/IlmanenFlowAxioms.lean`).
   4. Sync `roadmap/README.md` (preserving Theorem 3 errata) and `docs/knowledge-map.md`, verify SHA-256 & run `Model: "pro"` source review Steps 2–3, run `python3 scripts/check_contribution.py --base upstream/main`, open the single upstream PR to `FilSid/LeanGeometry:main`, and verify full cold root builds on upstream GitHub Actions CI.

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
