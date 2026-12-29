module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.EmbeddedSmoothness
import Mathlib.Util.AssertNoSorry

/-! # Independent public client tests for Ilmanen (1995), Theorem 2

Each `example` below states its expected conclusion explicitly and independently
of the theorem under test (so dropping any conjunct such as injectivity of the
selected slices, global support smoothness at `t = -1`, negative-time support
scaling, or local smooth embedded shrinker transfer at all `s < 0` breaks
compilation). The prescribed weak-limit tests exercise `IsWeakAreaBlowupAt`
for all three regimes (slicewise-proper, compact initially embedded, and
noncompact initially embedded) while preserving the caller's given limit `ν`.
-/

namespace LeanGeometryTests.IlmanenTheorem2

open Filter Function MeasureTheory Set TopologicalSpace LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

section ClientTests

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M]
    [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

-- 1. Direct blow-up smoothness at all negative times `s < 0`.
example
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position) :
    (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
    (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
    (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
      let a := Real.sqrt (-s)
      ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
        IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
        (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
          (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
        HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_blowup_embedded_shrinker_smooth hdim h hsel hInj

-- 2. Regular-locus multiplicity-smoothness at all negative times `s < 0`.
example
    {F : ℝ × M → E} {σ : ℝ → Measure M} {μ : ℝ → Measure E} {y : E} {T : ℝ}
    {k t : ℕ → ℝ} {S : ℕ → ProperImmersedSurfaceSlice M E} {ν : ℝ → Measure E}
    {W : Measure (SurfaceVarifoldPoint E)} {Λ : Measure E} [Λ.Regular]
    {A : Set E} {θ : E → ℝ} {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}
    {d C : ℝ} {B : ℝ → ℝ}
    (hdim : Module.finrank ℝ E = 3)
    (h : HasIntegralGaussianBlowup μ y T ν W A θ τ P d)
    (hsel : HasGaussianBlowupSelection F σ y T k t S W (ν (-1)) Λ C B)
    (hInj : ∀ j, Injective (S j).position) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q,
      HasCurvatureConcentrationSet S Λ (ν (-1)).support Q ε B ∧
      ∀ p ∈ (surfaceVarifoldMass W).support \ Q,
        IsMultiplicitySmoothEmbeddedShrinkerAt W θ p ∧
        IsSmoothEmbeddedShrinkerAt W p ∧
        ∀ s < 0,
          let a := Real.sqrt (-s)
          ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
            IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
            (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
              (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
            HasUnitSmoothShrinkerGraphAt V_p U₀ p :=
  theorem2_blowup_regular_locus_negative_time hdim h hsel hInj

-- 3. Regime 1: Slicewise-proper, slicewise-embedded 3D flow (zoom sequence).
example
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj : ∀ s ∈ Ico 0 T, Injective (fun x ↦ F (s, x)))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_slicewise_proper_embedded_tangent_flow_smooth
    hdim F hF hImm hProper hFlow hInj y hD hInitial hG hT k hp hz

-- 4. Regime 1 (prescribed weak limit `ν`): keeps the caller's `ν`.
example
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj : ∀ s ∈ Ico 0 T, Injective (fun x ↦ F (s, x)))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T)
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (k : ℕ → ℝ) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T k u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_prescribed_weak_blowup_slicewise_embedded_smooth
    hdim F hF hImm hProper hFlow hInj y hD hInitial hG hT hWeak

-- 5. Regime 2: Compact initially embedded 3D flow (zoom sequence).
example [CompactSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj0 : Injective (fun x ↦ F (0, x)))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_compact_embedded_tangent_flow_smooth
    hdim F hF hImm hFlow hInj0 y hD hInitial hG hT k hp hz

-- 6. Regime 2 (prescribed weak limit `ν`): compact initially embedded.
example [CompactSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj0 : Injective (fun x ↦ F (0, x)))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T)
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (k : ℕ → ℝ) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T k u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_prescribed_weak_blowup_compact_embedded_smooth
    hdim F hF hImm hFlow hInj0 y hD hInitial hG hT hWeak

-- 7. Regime 3a: Noncompact initially embedded 3D flow (bounded velocity, zoom sequence).
example
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hProp0 : IsProperMap (fun x ↦ F (0, x)))
    (hInj0 : Injective (fun x ↦ F (0, x)))
    (hData : ∀ T₁ ∈ Ico 0 T,
      ∃ (C_H : ℝ) (U_diag U_inner : Set (M × M)) (δ₀ δ_collar : ℝ),
        0 ≤ C_H ∧
        (∀ s ∈ Ioo 0 T₁, ∀ x, ‖materialImmersionMeanCurvature (fun w ↦ F (s, w)) x‖ ≤ C_H) ∧
        IsOpen U_diag ∧ IsOpen U_inner ∧
        diagonal M ⊆ U_inner ∧ closure U_inner ⊆ U_diag ∧
        (∀ s ∈ Icc 0 T₁, ∀ q ∈ U_diag, q.1 ≠ q.2 → F (s, q.1) ≠ F (s, q.2)) ∧
        0 < δ₀ ∧ (∀ q ∈ U_innerᶜ, δ₀ ^ 2 ≤ ‖F (0, q.1) - F (0, q.2)‖ ^ 2) ∧
        0 < δ_collar ∧
          (∀ s ∈ Icc 0 T₁, ∀ q ∈ frontier U_innerᶜ, δ_collar ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_noncompact_embedded_tangent_flow_smooth
    hdim F hF hImm hFlow hProp0 hInj0 hData y hD hInitial hG hT k hp hz

-- 8. Regime 3a (prescribed weak limit `ν`): noncompact bounded velocity.
example
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hProp0 : IsProperMap (fun x ↦ F (0, x)))
    (hInj0 : Injective (fun x ↦ F (0, x)))
    (hData : ∀ T₁ ∈ Ico 0 T,
      ∃ (C_H : ℝ) (U_diag U_inner : Set (M × M)) (δ₀ δ_collar : ℝ),
        0 ≤ C_H ∧
        (∀ s ∈ Ioo 0 T₁, ∀ x, ‖materialImmersionMeanCurvature (fun w ↦ F (s, w)) x‖ ≤ C_H) ∧
        IsOpen U_diag ∧ IsOpen U_inner ∧
        diagonal M ⊆ U_inner ∧ closure U_inner ⊆ U_diag ∧
        (∀ s ∈ Icc 0 T₁, ∀ q ∈ U_diag, q.1 ≠ q.2 → F (s, q.1) ≠ F (s, q.2)) ∧
        0 < δ₀ ∧ (∀ q ∈ U_innerᶜ, δ₀ ^ 2 ≤ ‖F (0, q.1) - F (0, q.2)‖ ^ 2) ∧
        0 < δ_collar ∧
          (∀ s ∈ Icc 0 T₁, ∀ q ∈ frontier U_innerᶜ, δ_collar ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T)
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (k : ℕ → ℝ) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T k u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_prescribed_weak_blowup_noncompact_embedded_smooth
    hdim F hF hImm hFlow hProp0 hInj0 hData y hD hInitial hG hT hWeak

-- 9. Regime 3b: Noncompact initially embedded 3D flow (separation at infinity, zoom sequence).
example
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj0 : Injective (fun x ↦ F (0, x)))
    (hSep : ∀ T₁ ∈ Ico 0 T,
      IsProperMap (fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) ∧
      ∃ (U_diag U_inner : Set (M × M)) (δ₀ δ_collar R_inf δ_inf : ℝ),
        IsOpen U_diag ∧ IsOpen U_inner ∧
        diagonal M ⊆ U_inner ∧ closure U_inner ⊆ U_diag ∧
        (∀ s ∈ Icc 0 T₁, ∀ q ∈ U_diag, q.1 ≠ q.2 → F (s, q.1) ≠ F (s, q.2)) ∧
        0 < δ₀ ∧ (∀ q ∈ U_innerᶜ, δ₀ ^ 2 ≤ ‖F (0, q.1) - F (0, q.2)‖ ^ 2) ∧
        0 < δ_collar ∧
          (∀ s ∈ Icc 0 T₁, ∀ q ∈ frontier U_innerᶜ, δ_collar ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2) ∧
        0 < δ_inf ∧ (∀ s ∈ Icc 0 T₁, ∀ q ∈ U_innerᶜ,
          (R_inf ≤ ‖F (s, q.1)‖ ∨ R_inf ≤ ‖F (s, q.2)‖) →
          δ_inf ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T) (k : ℕ → ℝ) (hp : ∀ j, 0 < k j) (hz : Tendsto k atTop (𝓝 0)) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (σ : ℕ → ℕ) (ν : ℝ → Measure E) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      StrictMono σ ∧ d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k (σ j)) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T (k ∘ σ) u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_noncompact_embedded_tangent_flow_smooth_of_separation_at_infinity
    hdim F hF hImm hFlow hInj0 hSep y hD hInitial hG hT k hp hz

-- 10. Regime 3b (prescribed weak limit `ν`): noncompact separation at infinity.
example
    (hdim : Module.finrank ℝ E = 3)
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    (hInj0 : Injective (fun x ↦ F (0, x)))
    (hSep : ∀ T₁ ∈ Ico 0 T,
      IsProperMap (fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) ∧
      ∃ (U_diag U_inner : Set (M × M)) (δ₀ δ_collar R_inf δ_inf : ℝ),
        IsOpen U_diag ∧ IsOpen U_inner ∧
        diagonal M ⊆ U_inner ∧ closure U_inner ⊆ U_diag ∧
        (∀ s ∈ Icc 0 T₁, ∀ q ∈ U_diag, q.1 ≠ q.2 → F (s, q.1) ≠ F (s, q.2)) ∧
        0 < δ₀ ∧ (∀ q ∈ U_innerᶜ, δ₀ ^ 2 ≤ ‖F (0, q.1) - F (0, q.2)‖ ^ 2) ∧
        0 < δ_collar ∧
          (∀ s ∈ Icc 0 T₁, ∀ q ∈ frontier U_innerᶜ, δ_collar ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2) ∧
        0 < δ_inf ∧ (∀ s ∈ Icc 0 T₁, ∀ q ∈ U_innerᶜ,
          (R_inf ≤ ‖F (s, q.1)‖ ∨ R_inf ≤ ‖F (s, q.2)‖) →
          δ_inf ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2))
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ z : E, ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball z q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {G : ℕ} (hG : materialTwiceCappedGenus ∞ (univ : Set M) ≤ (G : ℕ∞))
    (hT : 0 < T)
    {ν : ℝ → Measure E}
    (hWeak : IsWeakAreaBlowupAt (Ico 0 T)
      (fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))) y T ν) :
    let m := fun s ↦ (smoothFlowArea F hF s).map (fun x ↦ F (s, x))
    let C := gaussianBallGrowthConstant * D
    let B (R : ℝ) := (4 * Real.pi * (G : ℝ) + 96 * C) + (18 * C) * R ^ 2
    ∃ (k : ℕ → ℝ) (W : Measure (SurfaceVarifoldPoint E)) (A : Set E) (θ : E → ℝ)
      (τ : A → SurfacePlane E) (P : ℝ → E → SurfacePlane E) (d : ℝ)
      (Λ : Measure E) (u : ℕ → ℝ) (S : ℕ → ProperImmersedSurfaceSlice M E),
      d ∈ Icc 0 D ∧ HasIntegralGaussianBlowup m y T ν W A θ τ P d ∧
      Λ.Regular ∧
      (∀ t < 0, VagueMeasureTendsto (fun j ↦ parabolicAreaFlowRescale y T (k j) m t)
        atTop (ν t)) ∧
      HasGaussianBlowupSelection F (smoothFlowArea F hF) y T k u S W (ν (-1)) Λ C B ∧
      (∀ j, Injective (S j).position) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, IsSmoothEmbeddedShrinkerAt W p) ∧
      (∀ s < 0, (ν s).support = (fun x : E ↦ Real.sqrt (-s) • x) '' (ν (-1)).support) ∧
      (∀ p ∈ (surfaceVarifoldMass W).support, ∀ s < 0,
        let a := Real.sqrt (-s)
        ∃ (U₀ : Set E) (V_p : Measure (SurfaceVarifoldPoint E)),
          IsOpen U₀ ∧ p ∈ U₀ ∧ a • p ∈ (ν s).support ∧
          (ν s).support ∩ ((fun x : E ↦ a • x) '' U₀) =
            (fun x : E ↦ a • x) '' ((surfaceVarifoldMass V_p).support ∩ U₀) ∧
          HasUnitSmoothShrinkerGraphAt V_p U₀ p) :=
  theorem2_prescribed_weak_blowup_noncompact_embedded_smooth_of_separation_at_infinity
    hdim F hF hImm hFlow hInj0 hSep y hD hInitial hG hT hWeak

end ClientTests

assert_no_sorry LeanGeometry.Ilmanen1995.support_dilateAreaMeasure
assert_no_sorry LeanGeometry.Ilmanen1995.IsSmoothEmbeddedShrinkerAt.smooth_at_negative_time
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_of_punctured_decomposition_negative_time
assert_no_sorry LeanGeometry.Ilmanen1995.injective_slice_position_of_converging
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_blowup_regular_locus_negative_time
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_blowup_embedded_shrinker_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_slicewise_proper_embedded_tangent_flow_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_prescribed_weak_blowup_slicewise_embedded_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_compact_embedded_tangent_flow_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_prescribed_weak_blowup_compact_embedded_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.noncompact_mcf_preserves_embeddedness
assert_no_sorry LeanGeometry.Ilmanen1995.noncompact_mcf_preserves_embeddedness_of_separation_at_infinity
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_noncompact_embedded_tangent_flow_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_prescribed_weak_blowup_noncompact_embedded_smooth
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_noncompact_embedded_tangent_flow_smooth_of_separation_at_infinity
assert_no_sorry LeanGeometry.Ilmanen1995.theorem2_prescribed_weak_blowup_noncompact_embedded_smooth_of_separation_at_infinity

end LeanGeometryTests.IlmanenTheorem2
