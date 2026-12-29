module

public import LeanGeometry.Ilmanen1995.CompactEmbeddedPreservation
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Preservation of embeddedness along noncompact mean curvature flow of surfaces

In codimension 1 (`Module.finrank ℝ E = 3`), a smooth mean curvature flow of a
noncompact surface that is initially properly embedded remains injective and a
closed topological embedding on every slice `t ∈ [0, T)`.

We prove two theorems without `[CompactSpace M]`:
1. `noncompact_mcf_preserves_embeddedness_of_separation_at_infinity`:
   under slicewise/parabolic properness on `[0, T₁]`, a uniform diagonal
   injectivity neighborhood `U_diag`, a shrunken open neighborhood `U_inner`
   with `closure U_inner ⊆ U_diag`, positive initial separation and collar
   separation, and uniform positive separation outside a compact ambient ball
   `closedBall 0 R_∞`, any first-contact minimum is forced into a compact box
   and ruled out by the standard second-variation maximum principle.
2. `noncompact_mcf_preserves_embeddedness`:
   removes the separation-at-infinity hypothesis using the coercive logarithmic
   barrier
   `Φ_ε(t, p, q) = ‖F(t, p) - F(t, q)‖² + ε * (log (1 + ‖F(t, p)‖²) + log (1 + ‖F(t, q)‖²)) + 12 * ε * t`
   together with bounded mean curvature `‖H(s, x)‖ ≤ C_H` on `[0, T₁]`.
   Matched orthonormal frames `(e₁, e₂)` in `T_{p*}` and `(e₁, ẽ₂)` in `T_{q*}`
   satisfy the exact identity `‖e₂ - ẽ₂‖ = ‖n_p - n_q‖` where `n_p, n_q` are the
   unit normals parallel to `V_p = w + ε α_p F_p` and `V_q = w - ε α_q F_q`,
   yielding `0 ≤ 2 ⟪V_p, H_p⟫ - 2 ⟪V_q, H_q⟫ + 10 ε` in tension with
   `∂_t Φ_ε(t*, p*, q*) = 2 ⟪V_p, H_p⟫ - 2 ⟪V_q, H_q⟫ + 12 ε ≤ 0`.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section NoncompactHelpers

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Injectivity of the chart differential of a slice from `mfderiv` injectivity. -/
private theorem injective_fderiv_nativeChart_nc
    {f : M → E} {x₀ : M}
    (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hImm : Injective (mfderiv IP 𝓘(ℝ, E) f x₀)) :
    Injective (fderiv ℝ (f ∘ (chartAt Plane x₀).symm) (chartAt Plane x₀ x₀)) := by
  let a := chartAt Plane x₀
  have hx : x₀ ∈ a.source := mem_chart_source Plane x₀
  have hxt : a x₀ ∈ a.target := a.map_source hx
  have hleft : a.symm (a x₀) = x₀ := a.left_inv hx
  have hSymm : MDifferentiableAt IP IP a.symm (a x₀) :=
    ((contMDiffOn_chart_symm (H := Plane) (I := IP) (M := M) (x := x₀) (n := ∞)).contMDiffAt
      (a.open_target.mem_nhds hxt)).mdifferentiableAt (by simp)
  have hInv : MDifferentiableAt IP IP a (a.symm (a x₀)) := by
    rw [hleft]
    exact ((contMDiffOn_chart (H := Plane) (I := IP) (M := M) (x := x₀) (n := ∞)).contMDiffAt
      (a.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hSymmInj : Injective (mfderiv IP IP a.symm (a x₀)) := by
    intro u v huv
    have hComp : HasMFDerivAt IP IP (a ∘ a.symm) (a x₀)
        ((mfderiv IP IP a (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀))) :=
      hInv.hasMFDerivAt.comp (a x₀) hSymm.hasMFDerivAt
    have hId : HasMFDerivAt IP IP (a ∘ a.symm) (a x₀) (ContinuousLinearMap.id ℝ Plane) :=
      (hasMFDerivAt_id (a x₀)).congr_of_eventuallyEq
        ((a.open_target.eventually_mem hxt).mono fun z hz ↦ a.right_inv hz)
    have hEq := hComp.mfderiv.symm.trans hId.mfderiv
    have happ := congrArg (mfderiv IP IP a (a.symm (a x₀))) huv
    change ((mfderiv IP IP a (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀))) u =
      ((mfderiv IP IP a (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀))) v at happ
    rw [hEq] at happ
    exact happ
  have hDf : MDifferentiableAt IP 𝓘(ℝ, E) f (a.symm (a x₀)) :=
    hf.mdifferentiableAt (by simp)
  have hCompF : mfderiv IP 𝓘(ℝ, E) (f ∘ a.symm) (a x₀) =
      (mfderiv IP 𝓘(ℝ, E) f (a.symm (a x₀))).comp (mfderiv IP IP a.symm (a x₀)) :=
    mfderiv_comp (a x₀) hDf hSymm
  have hEqF : mfderiv IP 𝓘(ℝ, E) (f ∘ a.symm) (a x₀) = fderiv ℝ (f ∘ a.symm) (a x₀) :=
    mfderiv_eq_fderiv
  rw [← hEqF, hCompF, hleft]
  exact hImm.comp hSymmInj

/-- At a local minimum `0` of a `C²` scalar function `h`, the second derivative
at `0` is nonnegative. -/
private theorem second_deriv_nonneg_of_isLocalMin_nc {h : ℝ → ℝ} {r : ℝ}
    (hm : IsLocalMin h 0) (hd : ∀ᶠ s in 𝓝 0, DifferentiableAt ℝ h s)
    (h2 : HasDerivAt (deriv h) r 0) : 0 ≤ r := by
  by_contra! hneg
  have hder0 : deriv h 0 = 0 := hm.deriv_eq_zero
  have hlt : ∀ᶠ s in 𝓝[>] 0, deriv h s < 0 := by
    have hslope := h2.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
    filter_upwards [hslope, self_mem_nhdsWithin] with s hs hs_pos
    rw [hder0, sub_zero, smul_eq_mul, zero_add] at hs
    have := mul_lt_mul_of_pos_left hs hs_pos
    rw [mul_inv_cancel_left₀ hs_pos.ne', mul_zero] at this
    exact this
  have hball_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      h 0 ≤ h s ∧ deriv h s < 0 ∧ DifferentiableAt ℝ h s := by
    filter_upwards [nhdsWithin_le_nhds hm, hlt, nhdsWithin_le_nhds hd] with s hs_min hs_neg hs_d
    exact ⟨hs_min, hs_neg, hs_d⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hball_ev
  have h_sub : Ioo 0 δ ⊆ {s | h 0 ≤ h s ∧ deriv h s < 0 ∧ DifferentiableAt ℝ h s} := fun s hs ↦
    hδ ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hs.1] using hs.2, hs.1⟩
  have hanti : StrictAntiOn h (Icc 0 (δ / 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
    · intro s hs
      by_cases hs0 : s = 0
      · subst hs0; exact hd.self_of_nhds.continuousAt.continuousWithinAt
      · exact (h_sub ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), by linarith [hs.2]⟩).2.2.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (h_sub ⟨hs.1, by linarith [hs.2]⟩).2.1
  have hhalf_pos : (0 : ℝ) < δ / 2 := by linarith
  have hhalf_lt : δ / 2 < δ := by linarith
  have hlt_val := hanti ⟨le_rfl, hhalf_pos.le⟩ ⟨hhalf_pos.le, le_rfl⟩ hhalf_pos
  have hge_val := (h_sub ⟨hhalf_pos, hhalf_lt⟩).1
  linarith

private theorem hasDerivAt_ray_nc (z ξ : Plane) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ z + t • ξ) ξ s := by
  have h := (hasDerivAt_id' s).smul_const ξ
  have h2 := h.const_add z
  simpa only [one_smul] using h2

private theorem tendsto_ray_zero_nc (z ξ : Plane) :
    Tendsto (fun s : ℝ ↦ z + s • ξ) (𝓝 0) (𝓝 z) := by
  simpa only [zero_smul, add_zero] using (hasDerivAt_ray_nc z ξ 0).continuousAt.tendsto

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_fderiv_ray_nc {G : Plane → E} {z ξ : Plane}
    (hG : ContDiffAt ℝ 2 G z) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (z + s • ξ) ξ)
      (fderiv ℝ (fderiv ℝ G) z ξ ξ) 0 := by
  have hD : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) z :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ G (z + s • ξ))
      (fderiv ℝ (fderiv ℝ G) z ξ) 0 := by
    have hD0 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) (z + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using hD
    exact hD0.comp_hasDerivAt 0 (hasDerivAt_ray_nc z ξ 0)
  have hclm := hcomp.clm_apply (hasDerivAt_const 0 ξ)
  simpa only [ContinuousLinearMap.map_zero, add_zero] using hclm

omit [FiniteDimensional ℝ E] in
/-- Derivative of `s ↦ Real.log (1 + ‖g s‖²)` for a differentiable curve `g`. -/
private theorem hasDerivAt_log_one_add_norm_sq {g : ℝ → E} {v : E} {s : ℝ}
    (hg : HasDerivAt g v s) :
    HasDerivAt (fun t ↦ Real.log (1 + ‖g t‖ ^ 2))
      (2 * (1 + ‖g s‖ ^ 2)⁻¹ * ⟪g s, v⟫_ℝ) s := by
  have hpos : (1 + ‖g s‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hinner : HasDerivAt (fun t ↦ 1 + ‖g t‖ ^ 2) (2 * ⟪g s, v⟫_ℝ) s :=
    hg.norm_sq.const_add 1
  have hlog := hinner.log hpos
  convert hlog using 1
  ring

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Left-hand derivative nonpositivity for a scalar function achieving a new
low value at `tstar` after strictly exceeding `c` on `[0, tstar)`. -/
private theorem deriv_nonpos_of_gt_on_Ico
    {φ : ℝ → ℝ} {tstar r c : ℝ} (htstar : 0 < tstar)
    (hderiv : HasDerivAt φ r tstar)
    (heq : φ tstar = c)
    (hgt : ∀ t ∈ Ico 0 tstar, c < φ t) : r ≤ 0 := by
  have hslope := hderiv.tendsto_slope_zero_left
  have hneg_ev : ∀ᶠ h : ℝ in 𝓝[<] 0, h⁻¹ • (φ (tstar + h) - φ tstar) ≤ 0 := by
    have hmem : ∀ᶠ h : ℝ in 𝓝[<] 0, -tstar < h ∧ h < 0 :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr htstar))) self_mem_nhdsWithin
    filter_upwards [hmem] with h ⟨h1, h2⟩
    rw [smul_eq_mul, heq]
    have ht_mem : tstar + h ∈ Ico 0 tstar := ⟨by linarith, by linarith⟩
    exact (mul_neg_of_neg_of_pos (inv_lt_zero.mpr h2) (sub_pos.mpr (hgt _ ht_mem))).le
  exact le_of_tendsto hslope hneg_ev

omit [FiniteDimensional ℝ E] in
/-- Bounded velocity along a continuous curve on `[0, T₁]` gives uniform drift
bound `‖F(s, x) - F(0, x)‖ ≤ C_H * s`. -/
private theorem norm_sub_zero_le_of_velocity_bound
    {g : ℝ → E} {T₁ C_H : ℝ} (hT₁ : 0 ≤ T₁) (_hC_H : 0 ≤ C_H)
    (hcont : ContinuousOn g (Icc 0 T₁))
    (hderiv : ∀ u ∈ Ioo 0 T₁, ∃ v : E, HasDerivAt g v u ∧ ‖v‖ ≤ C_H) :
    ∀ s ∈ Icc 0 T₁, ‖g s - g 0‖ ≤ C_H * s := by
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hsub : ∀ δ ∈ Ioo (0 : ℝ) (s / 2), ‖g (s - δ) - g δ‖ ≤ C_H * (s - 2 * δ) := by
    intro δ hδ
    have hconv : Convex ℝ (Icc δ (s - δ)) := convex_Icc δ (s - δ)
    have hbound := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := deriv g) (C := C_H)
      (fun u hu ↦ by
        have hu_oo : u ∈ Ioo 0 T₁ :=
          ⟨lt_of_lt_of_le hδ.1 hu.1, lt_of_le_of_lt hu.2 (by linarith [hs.2, hδ.1])⟩
        obtain ⟨v, hv, _⟩ := hderiv u hu_oo
        rw [hv.deriv]
        exact hv.hasDerivWithinAt)
      (fun u hu ↦ by
        have hu_oo : u ∈ Ioo 0 T₁ :=
          ⟨lt_of_lt_of_le hδ.1 hu.1, lt_of_le_of_lt hu.2 (by linarith [hs.2, hδ.1])⟩
        obtain ⟨v, hv, hvn⟩ := hderiv u hu_oo
        rwa [hv.deriv])
      ⟨le_rfl, by linarith [hδ.2]⟩ ⟨by linarith [hδ.2], le_rfl⟩
    have hnorm : ‖(s - δ) - δ‖ = s - 2 * δ := by
      rw [Real.norm_of_nonneg (by linarith [hδ.2])]; ring
    rwa [hnorm] at hbound
  have hL : Tendsto (fun δ : ℝ ↦ ‖g (s - δ) - g δ‖) (𝓝[>] 0) (𝓝 ‖g s - g 0‖) := by
    have h1 : Tendsto (fun δ : ℝ ↦ g (s - δ)) (𝓝[>] 0) (𝓝 (g s)) := by
      have hm : Tendsto (fun δ : ℝ ↦ s - δ) (𝓝[>] 0) (𝓝[Icc 0 T₁] s) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using ((tendsto_const_nhds (x := s)).sub ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds))
        · filter_upwards [Ioo_mem_nhdsGT (half_pos hs_pos)] with δ hδ
          exact ⟨by linarith [hδ.2], by linarith [hδ.1, hs.2]⟩
      exact (hcont s hs).tendsto.comp hm
    have h2 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
      have hm : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝[Icc 0 T₁] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hs_pos)] with δ hδ
        exact ⟨hδ.1.le, by linarith [hδ.2, hs.2]⟩
      exact (hcont 0 ⟨le_rfl, hT₁⟩).tendsto.comp hm
    exact (h1.sub h2).norm
  have hR : Tendsto (fun δ : ℝ ↦ C_H * (s - 2 * δ)) (𝓝[>] 0) (𝓝 (C_H * s)) := by
    have hc : Continuous (fun δ : ℝ ↦ C_H * (s - 2 * δ)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hL hR
    (by filter_upwards [Ioo_mem_nhdsGT (half_pos hs_pos)] with δ hδ; exact hsub δ hδ)

omit [T2Space M] [ChartedSpace Plane M] [IsManifold IP ∞ M] in
/-- Uniform displacement bound on `[0, T₁]` implies properness of
`p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)` whenever the initial slice is proper. -/
private theorem isProperMap_prod_of_drift_bound
    {F : ℝ × M → E} {T₁ C_drift : ℝ} (_hC : 0 ≤ C_drift)
    (hF_cont : ContinuousOn F (Icc 0 T₁ ×ˢ univ))
    (hProp0 : IsProperMap (fun x : M ↦ F (0, x)))
    (hdrift : ∀ s ∈ Icc 0 T₁, ∀ x : M, ‖F (s, x) - F (0, x)‖ ≤ C_drift) :
    IsProperMap (fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) := by
  have hcont : Continuous (fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) :=
    hF_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ _⟩
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun B hB ↦ ?_⟩
  obtain ⟨R, hR⟩ := hB.isBounded.subset_closedBall (0 : E)
  let R' := max R 0 + C_drift
  have hsub : (fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) ⁻¹' B ⊆
      (univ : Set (Icc 0 T₁)) ×ˢ ((fun x : M ↦ F (0, x)) ⁻¹' Metric.closedBall 0 R') := by
    rintro ⟨⟨s, hs⟩, x⟩ hxB
    refine ⟨mem_univ _, ?_⟩
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖F (s, x)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR hxB
    have h2 : ‖F (0, x)‖ ≤ ‖F (s, x)‖ + ‖F (s, x) - F (0, x)‖ := by
      calc ‖F (0, x)‖ = ‖F (s, x) - (F (s, x) - F (0, x))‖ := by abel_nf
        _ ≤ ‖F (s, x)‖ + ‖F (s, x) - F (0, x)‖ := norm_sub_le _ _
    dsimp [R']
    linarith [hdrift s hs x, le_max_left R 0]
  have hcomp_prod : IsCompact ((univ : Set (Icc 0 T₁)) ×ˢ
      ((fun x : M ↦ F (0, x)) ⁻¹' Metric.closedBall 0 R')) :=
    isCompact_univ.prod (hProp0.isCompact_preimage (isCompact_closedBall 0 R'))
  exact hcomp_prod.of_isClosed_subset (hB.isClosed.preimage hcont) hsub

/-- For a 2-plane `Tp = (ℝ ∙ Vp)ᗮ` and `Tq = (ℝ ∙ Vq)ᗮ` inside a 3-dimensional
inner product space `E`, there exist orthonormal bases `(e₁, e₂)` of `Tp` and
`(e₁, ẽ₂)` of `Tq` sharing a common unit vector `e₁` such that
`‖e₂ - ẽ₂‖ = ‖np - nq‖`, where `np = ‖Vp‖⁻¹ • Vp` and `nq = ‖Vq‖⁻¹ • Vq`. -/
private theorem exists_matched_orthonormal_frames
    (hdim : Module.finrank ℝ E = 3)
    {Tp Tq : Submodule ℝ E} {Vp Vq : E}
    (hVp : Vp ≠ 0) (hVq : Vq ≠ 0)
    (hTp_eq : Tp = (Submodule.span ℝ {Vp})ᗮ)
    (hTq_eq : Tq = (Submodule.span ℝ {Vq})ᗮ) :
    ∃ (e₁ e₂ e₂' : E),
      e₁ ∈ Tp ∧ e₁ ∈ Tq ∧ e₂ ∈ Tp ∧ e₂' ∈ Tq ∧
      Orthonormal ℝ ![e₁, e₂] ∧ Orthonormal ℝ ![e₁, e₂'] ∧
      ‖e₂ - e₂'‖ = ‖‖Vp‖⁻¹ • Vp - ‖Vq‖⁻¹ • Vq‖ := by
  let np : E := ‖Vp‖⁻¹ • Vp
  let nq : E := ‖Vq‖⁻¹ • Vq
  have hnp_norm : ‖np‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg Vp)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hVp)]
  have hnq_norm : ‖nq‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg Vq)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hVq)]
  have hTp_dim : Module.finrank ℝ Tp = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {Vp})
    rw [finrank_span_singleton hVp, hdim, ← hTp_eq] at hsum
    omega
  have hTq_dim : Module.finrank ℝ Tq = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {Vq})
    rw [finrank_span_singleton hVq, hdim, ← hTq_eq] at hsum
    omega
  have hinter_pos : 0 < Module.finrank ℝ (Tp ⊓ Tq : Submodule ℝ E) := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Tp Tq
    have hsup_le : Module.finrank ℝ (Tp ⊔ Tq : Submodule ℝ E) ≤ 3 :=
      (Submodule.finrank_le _).trans_eq hdim
    omega
  have hinter_nt : Nontrivial (Tp ⊓ Tq : Submodule ℝ E) :=
    Module.nontrivial_of_finrank_pos hinter_pos
  obtain ⟨⟨u₁, hu₁⟩, hu₁_ne⟩ := exists_ne (0 : (Tp ⊓ Tq : Submodule ℝ E))
  have hu₁_ne' : u₁ ≠ 0 := fun h ↦ hu₁_ne (Subtype.ext h)
  let e₁ : E := ‖u₁‖⁻¹ • u₁
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁_ne')]
  have he₁_Tp : e₁ ∈ Tp := Tp.smul_mem _ hu₁.1
  have he₁_Tq : e₁ ∈ Tq := Tq.smul_mem _ hu₁.2
  have he₁_np : ⟪e₁, np⟫_ℝ = 0 := by
    have : e₁ ∈ (Submodule.span ℝ {Vp})ᗮ := hTp_eq ▸ he₁_Tp
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    simp [np, inner_smul_right, this]
  have he₁_nq : ⟪e₁, nq⟫_ℝ = 0 := by
    have : e₁ ∈ (Submodule.span ℝ {Vq})ᗮ := hTq_eq ▸ he₁_Tq
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    simp [nq, inner_smul_right, this]
  -- Pick a unit vector `e₂ ∈ Tp` orthogonal to `e₁`.
  let L₁ : Submodule ℝ Tp := Submodule.span ℝ {(⟨e₁, he₁_Tp⟩ : Tp)}
  have hL₁_perp_dim : Module.finrank ℝ L₁ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal L₁
    have hL₁_dim : Module.finrank ℝ L₁ = 1 :=
      finrank_span_singleton (fun h ↦ by
        have := congrArg (fun x : Tp ↦ ‖x.val‖) h
        simp [he₁_norm] at this)
    rw [hL₁_dim, hTp_dim] at hsum
    omega
  have hL₁_nt : Nontrivial L₁ᗮ := Module.nontrivial_of_finrank_pos (by rw [hL₁_perp_dim]; norm_num)
  obtain ⟨⟨⟨u₂, hu₂_Tp⟩, hu₂_orth⟩, hu₂_ne⟩ := exists_ne (0 : L₁ᗮ)
  have hu₂_ne' : u₂ ≠ 0 := fun h ↦ hu₂_ne (Subtype.ext (Subtype.ext h))
  let e₂ : E := ‖u₂‖⁻¹ • u₂
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u₂)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₂_ne')]
  have he₂_Tp : e₂ ∈ Tp := Tp.smul_mem _ hu₂_Tp
  have he₁_e₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    have h0 : ⟪(⟨e₁, he₁_Tp⟩ : Tp), (⟨u₂, hu₂_Tp⟩ : Tp)⟫_ℝ = 0 := by
      have := (Submodule.mem_orthogonal' L₁ ⟨u₂, hu₂_Tp⟩).mp hu₂_orth
        ⟨e₁, he₁_Tp⟩ (Submodule.subset_span (Set.mem_singleton _))
      rwa [real_inner_comm] at this
    change ⟪e₁, u₂⟫_ℝ = 0 at h0
    simp [e₂, inner_smul_right, h0]
  have he₂_np : ⟪e₂, np⟫_ℝ = 0 := by
    have : e₂ ∈ (Submodule.span ℝ {Vp})ᗮ := hTp_eq ▸ he₂_Tp
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    simp [np, inner_smul_right, this]
  -- Decompose `nq` in the orthonormal basis `(e₁, e₂, np)` of `E`.
  have hortho3 : Orthonormal ℝ ![e₁, e₂, np] := by
    rw [orthonormal_iff_ite]
    intro i j
    have he₂_e₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁_e₂
    have hnp_e₁ : ⟪np, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁_np
    have hnp_e₂ : ⟪np, e₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₂_np
    fin_cases i <;> fin_cases j <;>
      simp [he₁_norm, he₂_norm, hnp_norm,
        he₁_e₂, he₂_e₁, he₁_np, hnp_e₁, he₂_np, hnp_e₂]
  let b3 : Module.Basis (Fin 3) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hortho3.linearIndependent (by simp [hdim])
  have hb3_apply : ∀ i : Fin 3, b3 i = ![e₁, e₂, np] i := fun i ↦ by simp [b3]
  have hcoord : ∀ v : E, v = ⟪e₁, v⟫_ℝ • e₁ + ⟪e₂, v⟫_ℝ • e₂ + ⟪np, v⟫_ℝ • np := by
    intro v
    have hsum := (b3.sum_repr v).symm
    have hcoeff : ∀ i : Fin 3, b3.repr v i = ⟪![e₁, e₂, np] i, v⟫_ℝ := by
      intro i
      have h1 := congrArg (fun x ↦ ⟪![e₁, e₂, np] i, x⟫_ℝ) (b3.sum_repr v).symm
      rw [inner_sum] at h1
      have h2 : ∑ j : Fin 3, ⟪![e₁, e₂, np] i, b3.repr v j • b3 j⟫_ℝ = b3.repr v i := by
        simp only [inner_smul_right, hb3_apply, (orthonormal_iff_ite.mp hortho3)]
        simp
      exact h2.symm.trans h1.symm
    rw [Fin.sum_univ_three] at hsum
    simp only [hcoeff, hb3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hsum
    exact hsum
  let a : ℝ := ⟪np, nq⟫_ℝ
  let b : ℝ := ⟪e₂, nq⟫_ℝ
  have hnq_eq : nq = b • e₂ + a • np := by
    have := hcoord nq
    rw [he₁_nq, zero_smul, zero_add] at this
    exact this
  have hnp_e₂ : ⟪np, e₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₂_np
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h1 : ⟪nq, nq⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnq_norm]; norm_num
    rw [hnq_eq] at h1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₂_norm, hnp_norm,
      he₂_np, hnp_e₂] at h1
    nlinarith
  let e₂' : E := (-b) • np + a • e₂
  have he₂'_norm : ‖e₂'‖ = 1 := by
    have hsq : ‖e₂'‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [e₂']
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₂_norm, hnp_norm,
        he₂_np, hnp_e₂]
      nlinarith
    nlinarith [norm_nonneg e₂']
  have he₁_e₂' : ⟪e₁, e₂'⟫_ℝ = 0 := by
    have h1 : ⟪e₁, (-b) • np + a • e₂⟫_ℝ = (-b) * ⟪e₁, np⟫_ℝ + a * ⟪e₁, e₂⟫_ℝ := by
      rw [inner_add_right, inner_smul_right (x := e₁) (y := np) (-b),
        inner_smul_right (x := e₁) (y := e₂) a]
    change ⟪e₁, (-b) • np + a • e₂⟫_ℝ = 0
    rw [h1, he₁_np, he₁_e₂]
    ring
  have he₂'_nq : ⟪e₂', nq⟫_ℝ = 0 := by
    dsimp [e₂']
    rw [hnq_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₂_norm, hnp_norm,
      he₂_np, hnp_e₂]
    ring
  have he₂'_Tq : e₂' ∈ Tq := by
    rw [hTq_eq, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hVq_eq : Vq = ‖Vq‖ • nq := by
      simp [nq, smul_inv_smul₀ (norm_ne_zero_iff.mpr hVq)]
    rw [hVq_eq, inner_smul_right, he₂'_nq, mul_zero]
  have hnorm_eq : ‖e₂ - e₂'‖ = ‖np - nq‖ := by
    have h1 : ‖e₂ - e₂'‖ ^ 2 = b ^ 2 + (1 - a) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hd : e₂ - e₂' = b • np + (1 - a) • e₂ := by
        dsimp [e₂']; module
      rw [hd]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₂_norm, hnp_norm,
        he₂_np, hnp_e₂]
      ring
    have h2 : ‖np - nq‖ ^ 2 = b ^ 2 + (1 - a) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hd : np - nq = (1 - a) • np + (-b) • e₂ := by
        rw [hnq_eq]; module
      rw [hd]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₂_norm, hnp_norm,
        he₂_np, hnp_e₂]
      ring
    have hsq : ‖e₂ - e₂'‖ ^ 2 = ‖np - nq‖ ^ 2 := h1.trans h2.symm
    nlinarith [norm_nonneg (e₂ - e₂'), norm_nonneg (np - nq)]
  have hortho_p : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    have he₂_e₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁_e₂
    fin_cases i <;> fin_cases j <;>
      simp [he₁_norm, he₂_norm, he₁_e₂, he₂_e₁]
  have hortho_q : Orthonormal ℝ ![e₁, e₂'] := by
    rw [orthonormal_iff_ite]
    intro i j
    have he₂'_e₁ : ⟪e₂', e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₁_e₂'
    fin_cases i <;> fin_cases j <;>
      simp [he₁_norm, he₂'_norm, he₁_e₂', he₂'_e₁]
  exact ⟨e₁, e₂, e₂', he₁_Tp, he₁_Tq, he₂_Tp, he₂'_Tq, hortho_p, hortho_q, hnorm_eq⟩

omit [T2Space M] in
/-- Standard second spatial variation at a minimum of `‖f p - f q‖²` on `interior K`
with `w := f p - f q ≠ 0` (without `[CompactSpace M]`). -/
private theorem inner_meanCurvature_sub_nonneg_of_dist_min_nc
    (hdim : Module.finrank ℝ E = 3)
    {f : M → E} (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) f x))
    {K : Set (M × M)} {p q : M} (hpq : (p, q) ∈ interior K)
    (hmin : ∀ r ∈ K, ‖f p - f q‖ ^ 2 ≤ ‖f r.1 - f r.2‖ ^ 2)
    (hw : f p - f q ≠ 0) :
    0 ≤ 2 * ⟪f p - f q, materialImmersionMeanCurvature f p - materialImmersionMeanCurvature f q⟫_ℝ := by
  let a := chartAt Plane p
  let b := chartAt Plane q
  let zp := a p
  let zq := b q
  let Gp : Plane → E := f ∘ a.symm
  let Gq : Plane → E := f ∘ b.symm
  let w : E := f p - f q
  have hGp_eq : Gp zp = f p := congrArg f (a.left_inv (mem_chart_source Plane p))
  have hGq_eq : Gq zq = f q := congrArg f (b.left_inv (mem_chart_source Plane q))
  have hGp_c : ContDiffAt ℝ 2 Gp zp := by
    have h1 : ContMDiffOn IP 𝓘(ℝ, E) ∞ Gp a.target := hf.comp_contMDiffOn contMDiffOn_chart_symm
    exact ((h1.contMDiffAt (a.open_target.mem_nhds
      (a.map_source (mem_chart_source Plane p)))).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hGq_c : ContDiffAt ℝ 2 Gq zq := by
    have h1 : ContMDiffOn IP 𝓘(ℝ, E) ∞ Gq b.target := hf.comp_contMDiffOn contMDiffOn_chart_symm
    exact ((h1.contMDiffAt (b.open_target.mem_nhds
      (b.map_source (mem_chart_source Plane q)))).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hDp_inj : Injective (fderiv ℝ Gp zp) := injective_fderiv_nativeChart_nc hf (hImm p)
  have hDq_inj : Injective (fderiv ℝ Gq zq) := injective_fderiv_nativeChart_nc hf (hImm q)
  have hmin_chart : ∀ᶠ u : Plane × Plane in 𝓝 (zp, zq),
      ‖Gp zp - Gq zq‖ ^ 2 ≤ ‖Gp u.1 - Gq u.2‖ ^ 2 := by
    have hcont : ContinuousAt (fun u : Plane × Plane ↦ (a.symm u.1, b.symm u.2)) (zp, zq) :=
      (a.symm.continuousAt (a.map_source (mem_chart_source Plane p))).prodMap
        (b.symm.continuousAt (b.map_source (mem_chart_source Plane q)))
    have hK_mem : K ∈ 𝓝 (a.symm zp, b.symm zq) := by
      have : (a.symm zp, b.symm zq) = (p, q) :=
        Prod.ext (a.left_inv (mem_chart_source Plane p)) (b.left_inv (mem_chart_source Plane q))
      rw [this]
      exact mem_of_superset (isOpen_interior.mem_nhds hpq) interior_subset
    exact (hcont.eventually hK_mem).mono fun u hu ↦ by
      rw [hGp_eq, hGq_eq]
      exact hmin _ hu
  let Tp : Submodule ℝ E := LinearMap.range (fderiv ℝ Gp zp).toLinearMap
  let Tq : Submodule ℝ E := LinearMap.range (fderiv ℝ Gq zq).toLinearMap
  have hperp_p : ∀ ξ : Plane, ⟪w, fderiv ℝ Gp zp ξ⟫_ℝ = 0 := by
    intro ξ
    have hloc : IsLocalMin (fun s : ℝ ↦ ‖Gp (zp + s • ξ) - Gq zq‖ ^ 2) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp + s • ξ, zq)) (𝓝 0) (𝓝 (zp, zq)) :=
        (tendsto_ray_zero_nc zp ξ).prodMk_nhds tendsto_const_nhds
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [zero_smul, add_zero] using hs
    have hGp0 : HasFDerivAt Gp (fderiv ℝ Gp zp) (zp + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using (hGp_c.differentiableAt (by norm_num)).hasFDerivAt
    have hray : HasDerivAt (fun s : ℝ ↦ Gp (zp + s • ξ) - Gq zq) (fderiv ℝ Gp zp ξ) 0 :=
      (hGp0.comp_hasDerivAt 0 (hasDerivAt_ray_nc zp ξ 0)).sub_const (Gq zq)
    have hnormSq : HasDerivAt (fun s : ℝ ↦ ‖Gp (zp + s • ξ) - Gq zq‖ ^ 2)
        (2 * ⟪w, fderiv ℝ Gp zp ξ⟫_ℝ) 0 := by
      simpa only [zero_smul, add_zero, hGp_eq, hGq_eq, w] using hray.norm_sq
    linarith [hloc.hasDerivAt_eq_zero hnormSq]
  have hperp_q : ∀ ζ : Plane, ⟪w, fderiv ℝ Gq zq ζ⟫_ℝ = 0 := by
    intro ζ
    have hloc : IsLocalMin (fun s : ℝ ↦ ‖Gp zp - Gq (zq + s • ζ)‖ ^ 2) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp, zq + s • ζ)) (𝓝 0) (𝓝 (zp, zq)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_ray_zero_nc zq ζ)
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [zero_smul, add_zero] using hs
    have hGq0 : HasFDerivAt Gq (fderiv ℝ Gq zq) (zq + (0 : ℝ) • ζ) := by
      simpa only [zero_smul, add_zero] using (hGq_c.differentiableAt (by norm_num)).hasFDerivAt
    have hray : HasDerivAt (fun s : ℝ ↦ Gp zp - Gq (zq + s • ζ)) (-(fderiv ℝ Gq zq ζ)) 0 :=
      (hGq0.comp_hasDerivAt 0 (hasDerivAt_ray_nc zq ζ 0)).const_sub (Gp zp)
    have hnormSq : HasDerivAt (fun s : ℝ ↦ ‖Gp zp - Gq (zq + s • ζ)‖ ^ 2)
        (2 * ⟪w, -(fderiv ℝ Gq zq ζ)⟫_ℝ) 0 := by
      simpa only [zero_smul, add_zero, hGp_eq, hGq_eq, w] using hray.norm_sq
    have h0 := hloc.hasDerivAt_eq_zero hnormSq
    rw [inner_neg_right] at h0
    linarith
  have hw_Tp : w ∈ Tpᗮ := by
    intro v hv; obtain ⟨ξ, rfl⟩ := hv; rw [real_inner_comm]; exact hperp_p ξ
  have hw_Tq : w ∈ Tqᗮ := by
    intro v hv; obtain ⟨ζ, rfl⟩ := hv; rw [real_inner_comm]; exact hperp_q ζ
  have hfin_perp : Module.finrank ℝ (Submodule.span ℝ {w})ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {w})
    rw [finrank_span_singleton hw, hdim] at hsum
    omega
  have hTp_eq : Tp = (Submodule.span ℝ {w})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (fun v hv ↦ by rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hw_Tp v hv)
      (by
        rw [LinearMap.finrank_range_of_inj (show Injective (fderiv ℝ Gp zp).toLinearMap from hDp_inj),
          hfin_perp]
        simp)
  have hTq_eq : Tq = (Submodule.span ℝ {w})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (fun v hv ↦ by rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hw_Tq v hv)
      (by
        rw [LinearMap.finrank_range_of_inj (show Injective (fderiv ℝ Gq zq).toLinearMap from hDq_inj),
          hfin_perp]
        simp)
  have hTpTq : Tp = Tq := hTp_eq.trans hTq_eq.symm
  have hdimP : Module.finrank ℝ Plane = 2 := by simp
  obtain ⟨bp, hbp⟩ := exists_orthonormal_inducedChartFrame hdimP hDp_inj
  have hmem_q : ∀ i : Fin 2, fderiv ℝ Gp zp (bp i) ∈ LinearMap.range (fderiv ℝ Gq zq).toLinearMap :=
    fun i ↦ by
      have : fderiv ℝ Gp zp (bp i) ∈ Tq := hTpTq ▸ (show fderiv ℝ Gp zp (bp i) ∈ Tp from ⟨bp i, rfl⟩)
      exact this
  let eq_v : Fin 2 → Plane := fun i ↦
    (LinearEquiv.ofInjective (fderiv ℝ Gq zq).toLinearMap hDq_inj).symm ⟨fderiv ℝ Gp zp (bp i), hmem_q i⟩
  have hmap_q : ∀ i : Fin 2, fderiv ℝ Gq zq (eq_v i) = fderiv ℝ Gp zp (bp i) := fun i ↦
    congrArg Subtype.val
      ((LinearEquiv.ofInjective (fderiv ℝ Gq zq).toLinearMap hDq_inj).apply_symm_apply _)
  have heq_v_linind : LinearIndependent ℝ eq_v := by
    apply LinearIndependent.of_comp (fderiv ℝ Gq zq).toLinearMap
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hmap_q] using hbp.linearIndependent
  let bq : Module.Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank heq_v_linind (by simp)
  have hbq_apply : ∀ i, bq i = eq_v i := fun i ↦ by simp [bq]
  have hbq : Orthonormal ℝ (fun i ↦ fderiv ℝ Gq zq (bq i)) := by
    simpa only [hbq_apply, hmap_q] using hbp
  have hsec : ∀ i : Fin 2,
      0 ≤ ⟪w, fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i) - fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)⟫_ℝ := by
    intro i
    let ξ := bp i
    let ζ := bq i
    let d : ℝ → E := fun s ↦ Gp (zp + s • ξ) - Gq (zq + s • ζ)
    have hloc : IsLocalMin (fun s : ℝ ↦ ‖d s‖ ^ 2) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp + s • ξ, zq + s • ζ)) (𝓝 0) (𝓝 (zp, zq)) :=
        (tendsto_ray_zero_nc zp ξ).prodMk_nhds (tendsto_ray_zero_nc zq ζ)
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [d, zero_smul, add_zero] using hs
    have hd_ev : ∀ᶠ s : ℝ in 𝓝 0,
        ContDiffAt ℝ 2 Gp (zp + s • ξ) ∧ ContDiffAt ℝ 2 Gq (zq + s • ζ) :=
      ((tendsto_ray_zero_nc zp ξ).eventually (hGp_c.eventually (by simp))).and
        ((tendsto_ray_zero_nc zq ζ).eventually (hGq_c.eventually (by simp)))
    have hray_d : ∀ s, ContDiffAt ℝ 2 Gp (zp + s • ξ) → ContDiffAt ℝ 2 Gq (zq + s • ζ) →
        HasDerivAt d (fderiv ℝ Gp (zp + s • ξ) ξ - fderiv ℝ Gq (zq + s • ζ) ζ) s := by
      intro s hp_s hq_s
      exact ((hp_s.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ray_nc zp ξ s)).sub
        ((hq_s.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ray_nc zq ζ s))
    let v : ℝ → E := fun s ↦ fderiv ℝ Gp (zp + s • ξ) ξ - fderiv ℝ Gq (zq + s • ζ) ζ
    have hv0 : v 0 = 0 := by
      simp only [v, zero_smul, add_zero, ξ, ζ, hbq_apply, hmap_q, sub_self]
    have hderiv_ev : deriv (fun s : ℝ ↦ ‖d s‖ ^ 2) =ᶠ[𝓝 0] fun s ↦ 2 * ⟪d s, v s⟫_ℝ :=
      hd_ev.mono fun s ⟨hp_s, hq_s⟩ ↦ (hray_d s hp_s hq_s).norm_sq.deriv
    have hDv : HasDerivAt v (fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ) 0 :=
      (hasDerivAt_fderiv_ray_nc hGp_c).sub (hasDerivAt_fderiv_ray_nc hGq_c)
    have hDd0 : HasDerivAt d (v 0) 0 := hray_d 0 (by simpa using hGp_c) (by simpa using hGq_c)
    have hsecond : HasDerivAt (deriv (fun s : ℝ ↦ ‖d s‖ ^ 2))
        (2 * ⟪w, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ) 0 := by
      have hinner := (hDd0.inner ℝ hDv).const_mul 2
      have hval : 2 * (⟪d 0, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ +
          ⟪v 0, v 0⟫_ℝ) =
          2 * ⟪w, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ := by
        have hd0 : d 0 = w := by simp only [d, zero_smul, add_zero, hGp_eq, hGq_eq, w]
        rw [hd0, hv0, inner_zero_left, add_zero]
      rw [hval] at hinner
      exact hinner.congr_of_eventuallyEq hderiv_ev
    have hdiff_ev : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ (fun t : ℝ ↦ ‖d t‖ ^ 2) s :=
      hd_ev.mono fun s ⟨hp_s, hq_s⟩ ↦ (hray_d s hp_s hq_s).norm_sq.differentiableAt
    have hnonneg : 0 ≤ 2 * ⟪w, fderiv ℝ (fderiv ℝ Gp) zp ξ ξ - fderiv ℝ (fderiv ℝ Gq) zq ζ ζ⟫_ℝ :=
      second_deriv_nonneg_of_isLocalMin_nc hloc hdiff_ev hsecond
    linarith
  have hspan_p : Submodule.span ℝ (range (fun i ↦ fderiv ℝ Gp zp (bp i))) = Tp := by
    rw [Set.range_comp' (fderiv ℝ Gp zp) bp]
    change Submodule.span ℝ ((fderiv ℝ Gp zp).toLinearMap '' range bp) = Tp
    rw [← Submodule.map_span, bp.span_eq, Submodule.map_top]
  have hspan_q : Submodule.span ℝ (range (fun i ↦ fderiv ℝ Gq zq (bq i))) = Tq := by
    rw [Set.range_comp' (fderiv ℝ Gq zq) bq]
    change Submodule.span ℝ ((fderiv ℝ Gq zq).toLinearMap '' range bq) = Tq
    rw [← Submodule.map_span, bq.span_eq, Submodule.map_top]
  have hsum : 0 ≤ ∑ i : Fin 2, ⟪w, chartNormalHessian Gp zp bp (bp i) (bp i) -
      chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hp_proj : ⟪w, chartNormalHessian Gp zp bp (bp i) (bp i)⟫_ℝ =
        ⟪w, fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i)⟫_ℝ := by
      let v := fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i)
      change ⟪w, (Submodule.span ℝ (range (fun j ↦ fderiv ℝ Gp zp (bp j))))ᗮ.starProjection v⟫_ℝ = ⟪w, v⟫_ℝ
      rw [hspan_p]
      have hdecomp : Tp.starProjection v + Tpᗮ.starProjection v = v :=
        Submodule.starProjection_add_starProjection_orthogonal v
      have horth : ⟪w, Tp.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hw_Tp (Tp.starProjection v) (Tp.starProjection_apply_mem v)
      have := congrArg (fun x ↦ ⟪w, x⟫_ℝ) hdecomp
      rw [inner_add_right, horth, zero_add] at this
      exact this
    have hq_proj : ⟪w, chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ =
        ⟪w, fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)⟫_ℝ := by
      let v := fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)
      change ⟪w, (Submodule.span ℝ (range (fun j ↦ fderiv ℝ Gq zq (bq j))))ᗮ.starProjection v⟫_ℝ = ⟪w, v⟫_ℝ
      rw [hspan_q]
      have hdecomp : Tq.starProjection v + Tqᗮ.starProjection v = v :=
        Submodule.starProjection_add_starProjection_orthogonal v
      have horth : ⟪w, Tq.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hw_Tq (Tq.starProjection v) (Tq.starProjection_apply_mem v)
      have := congrArg (fun x ↦ ⟪w, x⟫_ℝ) hdecomp
      rw [inner_add_right, horth, zero_add] at this
      exact this
    rw [inner_sub_right, hp_proj, hq_proj, ← inner_sub_right]
    exact hsec i
  have hBasis : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext i; fin_cases i <;> simp
  have hHp : materialImmersionMeanCurvature f p = ∑ i : Fin 2, chartNormalHessian Gp zp bp (bp i) (bp i) := by
    change chartMeanCurvatureVector Gp frame zp = _
    rw [hBasis]
    exact chartMeanCurvatureVector_eq_sum_orthonormal Gp (Module.Basis.finTwoProd ℝ) bp zp hbp
  have hHq : materialImmersionMeanCurvature f q = ∑ i : Fin 2, chartNormalHessian Gq zq bq (bq i) (bq i) := by
    change chartMeanCurvatureVector Gq frame zq = _
    rw [hBasis]
    exact chartMeanCurvatureVector_eq_sum_orthonormal Gq (Module.Basis.finTwoProd ℝ) bq zq hbq
  have hrew : ∑ i : Fin 2, ⟪w, chartNormalHessian Gp zp bp (bp i) (bp i) -
      chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ =
      ⟪w, materialImmersionMeanCurvature f p - materialImmersionMeanCurvature f q⟫_ℝ := by
    rw [hHp, hHq, ← Finset.sum_sub_distrib, inner_sum]
  linarith

omit [T2Space M] in
/-- Second spatial variation inequality for the coercive logarithmic barrier
`ψ(p, q) = ‖f p - f q‖² + ε * (log (1 + ‖f p‖²) + log (1 + ‖f q‖²))`
at an interior minimum `(p, q) ∈ interior K` with `‖f p - f q‖² ≥ ε₀ / 2`. -/
private theorem inner_meanCurvature_barrier_ineq
    (hdim : Module.finrank ℝ E = 3)
    {f : M → E} (hf : ContMDiff IP 𝓘(ℝ, E) ∞ f)
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) f x))
    {K : Set (M × M)} {p q : M} (hpq : (p, q) ∈ interior K)
    {ε ε₀ : ℝ} (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hε_small : ε ≤ ε₀ / 32) (hε_sqrt : ε ≤ Real.sqrt (ε₀ / 2))
    (hw_sq : ε₀ / 2 ≤ ‖f p - f q‖ ^ 2)
    (hmin : ∀ r ∈ K,
      ‖f p - f q‖ ^ 2 + ε * (Real.log (1 + ‖f p‖ ^ 2) + Real.log (1 + ‖f q‖ ^ 2)) ≤
      ‖f r.1 - f r.2‖ ^ 2 + ε * (Real.log (1 + ‖f r.1‖ ^ 2) + Real.log (1 + ‖f r.2‖ ^ 2))) :
    0 ≤ 2 * ⟪f p - f q + (ε * (1 + ‖f p‖ ^ 2)⁻¹) • f p,
          materialImmersionMeanCurvature f p⟫_ℝ -
        2 * ⟪f p - f q - (ε * (1 + ‖f q‖ ^ 2)⁻¹) • f q,
          materialImmersionMeanCurvature f q⟫_ℝ + 10 * ε := by
  let a := chartAt Plane p
  let b := chartAt Plane q
  let zp := a p
  let zq := b q
  let Gp : Plane → E := f ∘ a.symm
  let Gq : Plane → E := f ∘ b.symm
  let xp : E := f p
  let xq : E := f q
  let w : E := xp - xq
  let αp : ℝ := (1 + ‖xp‖ ^ 2)⁻¹
  let αq : ℝ := (1 + ‖xq‖ ^ 2)⁻¹
  let Vp : E := w + (ε * αp) • xp
  let Vq : E := w - (ε * αq) • xq
  have hGp_eq : Gp zp = xp := congrArg f (a.left_inv (mem_chart_source Plane p))
  have hGq_eq : Gq zq = xq := congrArg f (b.left_inv (mem_chart_source Plane q))
  have hGp_c : ContDiffAt ℝ 2 Gp zp := by
    have h1 : ContMDiffOn IP 𝓘(ℝ, E) ∞ Gp a.target := hf.comp_contMDiffOn contMDiffOn_chart_symm
    exact ((h1.contMDiffAt (a.open_target.mem_nhds
      (a.map_source (mem_chart_source Plane p)))).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hGq_c : ContDiffAt ℝ 2 Gq zq := by
    have h1 : ContMDiffOn IP 𝓘(ℝ, E) ∞ Gq b.target := hf.comp_contMDiffOn contMDiffOn_chart_symm
    exact ((h1.contMDiffAt (b.open_target.mem_nhds
      (b.map_source (mem_chart_source Plane q)))).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hDp_inj : Injective (fderiv ℝ Gp zp) := injective_fderiv_nativeChart_nc hf (hImm p)
  have hDq_inj : Injective (fderiv ℝ Gq zq) := injective_fderiv_nativeChart_nc hf (hImm q)
  have hαp_pos : 0 < αp := inv_pos.mpr (by positivity)
  have hαq_pos : 0 < αq := inv_pos.mpr (by positivity)
  have hαp_le : αp ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖xp‖])
  have hαq_le : αq ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖xq‖])
  have hαp_norm : ‖αp • xp‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hαp_pos.le, ← div_eq_inv_mul,
      div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖xp‖ ^ 2)]
    nlinarith [sq_nonneg (‖xp‖ - 1)]
  have hαq_norm : ‖αq • xq‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hαq_pos.le, ← div_eq_inv_mul,
      div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖xq‖ ^ 2)]
    nlinarith [sq_nonneg (‖xq‖ - 1)]
  have hw_lb : Real.sqrt (ε₀ / 2) ≤ ‖w‖ := by
    calc Real.sqrt (ε₀ / 2) ≤ Real.sqrt (‖w‖ ^ 2) := Real.sqrt_le_sqrt hw_sq
      _ = ‖w‖ := Real.sqrt_sq (norm_nonneg w)
  have hw_pos : 0 < ‖w‖ := (Real.sqrt_pos.mpr (by positivity)).trans_le hw_lb
  have hVp_diff : ‖Vp - w‖ ≤ ε / 2 := by
    have : Vp - w = ε • (αp • xp) := by dsimp [Vp]; rw [smul_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
  have hVq_diff : ‖Vq - w‖ ≤ ε / 2 := by
    have : Vq - w = -(ε • (αq • xq)) := by dsimp [Vq]; rw [smul_smul]; abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
  have hVpVq_diff : ‖Vp - Vq‖ ≤ ε := by
    calc ‖Vp - Vq‖ = ‖(Vp - w) - (Vq - w)‖ := by abel_nf
      _ ≤ ‖Vp - w‖ + ‖Vq - w‖ := norm_sub_le _ _
      _ ≤ ε := by linarith
  have hVp_lb : ‖w‖ / 2 ≤ ‖Vp‖ := by
    have htri : ‖w‖ ≤ ‖Vp‖ + ‖Vp - w‖ := by
      calc ‖w‖ = ‖Vp - (Vp - w)‖ := by abel_nf
        _ ≤ ‖Vp‖ + ‖Vp - w‖ := norm_sub_le _ _
    linarith [hε_sqrt.trans hw_lb]
  have hVq_lb : ‖w‖ / 2 ≤ ‖Vq‖ := by
    have htri : ‖w‖ ≤ ‖Vq‖ + ‖Vq - w‖ := by
      calc ‖w‖ = ‖Vq - (Vq - w)‖ := by abel_nf
        _ ≤ ‖Vq‖ + ‖Vq - w‖ := norm_sub_le _ _
    linarith [hε_sqrt.trans hw_lb]
  have hVp_ne : Vp ≠ 0 := norm_pos_iff.mp (by linarith)
  have hVq_ne : Vq ≠ 0 := norm_pos_iff.mp (by linarith)
  -- Local minimum inequality in charts.
  let ψC : Plane × Plane → ℝ := fun u ↦
    ‖Gp u.1 - Gq u.2‖ ^ 2 + ε * (Real.log (1 + ‖Gp u.1‖ ^ 2) + Real.log (1 + ‖Gq u.2‖ ^ 2))
  have hmin_chart : ∀ᶠ u : Plane × Plane in 𝓝 (zp, zq), ψC (zp, zq) ≤ ψC u := by
    have hcont : ContinuousAt (fun u : Plane × Plane ↦ (a.symm u.1, b.symm u.2)) (zp, zq) :=
      (a.symm.continuousAt (a.map_source (mem_chart_source Plane p))).prodMap
        (b.symm.continuousAt (b.map_source (mem_chart_source Plane q)))
    have hK_mem : K ∈ 𝓝 (a.symm zp, b.symm zq) := by
      have : (a.symm zp, b.symm zq) = (p, q) :=
        Prod.ext (a.left_inv (mem_chart_source Plane p)) (b.left_inv (mem_chart_source Plane q))
      rw [this]
      exact mem_of_superset (isOpen_interior.mem_nhds hpq) interior_subset
    exact (hcont.eventually hK_mem).mono fun u hu ↦ by
      dsimp only [ψC]; rw [hGp_eq, hGq_eq]
      exact hmin _ hu
  -- First variation: Vp ⊥ Tp and Vq ⊥ Tq.
  let Tp : Submodule ℝ E := LinearMap.range (fderiv ℝ Gp zp).toLinearMap
  let Tq : Submodule ℝ E := LinearMap.range (fderiv ℝ Gq zq).toLinearMap
  have hVp_Tp : Vp ∈ Tpᗮ := by
    intro v hv; obtain ⟨ξ, rfl⟩ := hv; rw [real_inner_comm]
    have hloc : IsLocalMin (fun s : ℝ ↦ ψC (zp + s • ξ, zq)) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp + s • ξ, zq)) (𝓝 0) (𝓝 (zp, zq)) :=
        (tendsto_ray_zero_nc zp ξ).prodMk_nhds tendsto_const_nhds
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [zero_smul, add_zero] using hs
    have hGp0 : HasFDerivAt Gp (fderiv ℝ Gp zp) (zp + (0 : ℝ) • ξ) := by
      simpa only [zero_smul, add_zero] using (hGp_c.differentiableAt (by norm_num)).hasFDerivAt
    have hgp : HasDerivAt (fun s : ℝ ↦ Gp (zp + s • ξ)) (fderiv ℝ Gp zp ξ) 0 :=
      hGp0.comp_hasDerivAt 0 (hasDerivAt_ray_nc zp ξ 0)
    have h1 := (hgp.sub_const (Gq zq)).norm_sq
    have h2 := ((hasDerivAt_log_one_add_norm_sq hgp).add_const (Real.log (1 + ‖Gq zq‖ ^ 2))).const_mul ε
    have htot := h1.add h2
    have h0 := hloc.hasDerivAt_eq_zero htot
    simp only [zero_smul, add_zero, hGp_eq, hGq_eq] at h0
    have h0' : 2 * ⟪w, fderiv ℝ Gp zp ξ⟫_ℝ + ε * (2 * αp * ⟪xp, fderiv ℝ Gp zp ξ⟫_ℝ) = 0 := by
      simpa only [w, αp, add_zero] using h0
    have heq : 2 * ⟪Vp, fderiv ℝ Gp zp ξ⟫_ℝ =
        2 * ⟪w, fderiv ℝ Gp zp ξ⟫_ℝ + ε * (2 * αp * ⟪xp, fderiv ℝ Gp zp ξ⟫_ℝ) := by
      change 2 * ⟪w + (ε * αp) • xp, fderiv ℝ Gp zp ξ⟫_ℝ = _
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    have hmul : 2 * ⟪Vp, fderiv ℝ Gp zp ξ⟫_ℝ = 0 := heq.trans h0'
    change ⟪Vp, fderiv ℝ Gp zp ξ⟫_ℝ = 0
    linarith
  have hVq_Tq : Vq ∈ Tqᗮ := by
    intro v hv; obtain ⟨ζ, rfl⟩ := hv; rw [real_inner_comm]
    have hloc : IsLocalMin (fun s : ℝ ↦ ψC (zp, zq + s • ζ)) 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp, zq + s • ζ)) (𝓝 0) (𝓝 (zp, zq)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_ray_zero_nc zq ζ)
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [zero_smul, add_zero] using hs
    have hGq0 : HasFDerivAt Gq (fderiv ℝ Gq zq) (zq + (0 : ℝ) • ζ) := by
      simpa only [zero_smul, add_zero] using (hGq_c.differentiableAt (by norm_num)).hasFDerivAt
    have hgq : HasDerivAt (fun s : ℝ ↦ Gq (zq + s • ζ)) (fderiv ℝ Gq zq ζ) 0 :=
      hGq0.comp_hasDerivAt 0 (hasDerivAt_ray_nc zq ζ 0)
    have h1 := (hgq.const_sub (Gp zp)).norm_sq
    have h2 := ((hasDerivAt_log_one_add_norm_sq hgq).const_add (Real.log (1 + ‖Gp zp‖ ^ 2))).const_mul ε
    have htot := h1.add h2
    have h0 := hloc.hasDerivAt_eq_zero htot
    simp only [zero_smul, add_zero, hGp_eq, hGq_eq, inner_neg_right] at h0
    have h0' : 2 * -⟪w, fderiv ℝ Gq zq ζ⟫_ℝ + ε * (2 * αq * ⟪xq, fderiv ℝ Gq zq ζ⟫_ℝ) = 0 := by
      simpa only [w, αq, zero_add] using h0
    have heq : 2 * ⟪Vq, fderiv ℝ Gq zq ζ⟫_ℝ =
        2 * ⟪w, fderiv ℝ Gq zq ζ⟫_ℝ - ε * (2 * αq * ⟪xq, fderiv ℝ Gq zq ζ⟫_ℝ) := by
      change 2 * ⟪w - (ε * αq) • xq, fderiv ℝ Gq zq ζ⟫_ℝ = _
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
    have hmul : 2 * ⟪Vq, fderiv ℝ Gq zq ζ⟫_ℝ = 0 := by linarith
    change ⟪Vq, fderiv ℝ Gq zq ζ⟫_ℝ = 0
    linarith
  have hfin_p : Module.finrank ℝ (Submodule.span ℝ {Vp})ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {Vp})
    rw [finrank_span_singleton hVp_ne, hdim] at hsum; omega
  have hfin_q : Module.finrank ℝ (Submodule.span ℝ {Vq})ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {Vq})
    rw [finrank_span_singleton hVq_ne, hdim] at hsum; omega
  have hTp_eq : Tp = (Submodule.span ℝ {Vp})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (fun v hv ↦ by rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hVp_Tp v hv)
      (by
        rw [LinearMap.finrank_range_of_inj (show Injective (fderiv ℝ Gp zp).toLinearMap from hDp_inj),
          hfin_p]; simp)
  have hTq_eq : Tq = (Submodule.span ℝ {Vq})ᗮ :=
    Submodule.eq_of_le_of_finrank_eq
      (fun v hv ↦ by rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hVq_Tq v hv)
      (by
        rw [LinearMap.finrank_range_of_inj (show Injective (fderiv ℝ Gq zq).toLinearMap from hDq_inj),
          hfin_q]; simp)
  -- Matched orthonormal frames (e₁, e₂) in Tp and (e₁, e₂') in Tq.
  obtain ⟨e₁, e₂, e₂', he₁_Tp, he₁_Tq, he₂_Tp, he₂'_Tq, hortho_p, hortho_q, he₂_diff⟩ :=
    exists_matched_orthonormal_frames hdim hVp_ne hVq_ne hTp_eq hTq_eq
  -- Bound `‖e₂ - e₂'‖² ≤ ε`.
  have hnp_nq_le : ‖‖Vp‖⁻¹ • Vp - ‖Vq‖⁻¹ • Vq‖ ≤ 4 * ε / ‖w‖ := by
    have hdecomp : ‖Vp‖⁻¹ • Vp - ‖Vq‖⁻¹ • Vq =
        ‖Vp‖⁻¹ • (Vp - Vq) + (‖Vp‖⁻¹ - ‖Vq‖⁻¹) • Vq := by
      module
    have h1 : ‖‖Vp‖⁻¹ • (Vp - Vq)‖ = ‖Vp - Vq‖ / ‖Vp‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg Vp)), div_eq_inv_mul]
    have h2 : ‖(‖Vp‖⁻¹ - ‖Vq‖⁻¹) • Vq‖ = |‖Vq‖ - ‖Vp‖| / ‖Vp‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hne_p : ‖Vp‖ ≠ 0 := norm_ne_zero_iff.mpr hVp_ne
      have hne_q : ‖Vq‖ ≠ 0 := norm_ne_zero_iff.mpr hVq_ne
      have : ‖Vp‖⁻¹ - ‖Vq‖⁻¹ = (‖Vq‖ - ‖Vp‖) / (‖Vp‖ * ‖Vq‖) := by
        field_simp [hne_p, hne_q]
      rw [this, abs_div, abs_of_pos (mul_pos (norm_pos_iff.mpr hVp_ne) (norm_pos_iff.mpr hVq_ne))]
      field_simp [hne_p, hne_q]
    have h3 : |‖Vq‖ - ‖Vp‖| ≤ ‖Vp - Vq‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le Vp Vq
    calc ‖‖Vp‖⁻¹ • Vp - ‖Vq‖⁻¹ • Vq‖
        ≤ ‖‖Vp‖⁻¹ • (Vp - Vq)‖ + ‖(‖Vp‖⁻¹ - ‖Vq‖⁻¹) • Vq‖ := hdecomp ▸ norm_add_le _ _
      _ = (‖Vp - Vq‖ + |‖Vq‖ - ‖Vp‖|) / ‖Vp‖ := by rw [h1, h2, add_div]
      _ ≤ (2 * ‖Vp - Vq‖) / ‖Vp‖ := by gcongr; linarith
      _ ≤ (2 * ε) / (‖w‖ / 2) := by
          exact div_le_div₀ (by positivity) (by linarith) (by positivity) hVp_lb
      _ = 4 * ε / ‖w‖ := by field_simp [hw_pos.ne']; ring
  have he₂_sq_le : 2 * ‖e₂ - e₂'‖ ^ 2 ≤ 2 * ε := by
    have h1 : ‖e₂ - e₂'‖ ^ 2 ≤ (4 * ε / ‖w‖) ^ 2 := by
      rw [he₂_diff]; exact pow_le_pow_left₀ (norm_nonneg _) hnp_nq_le 2
    have h2 : (4 * ε / ‖w‖) ^ 2 = 16 * ε ^ 2 / ‖w‖ ^ 2 := by ring
    have h3 : 16 * ε ^ 2 / ‖w‖ ^ 2 ≤ 16 * ε ^ 2 / (ε₀ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hw_sq
    have h4 : 16 * ε ^ 2 / (ε₀ / 2) = 32 * ε ^ 2 / ε₀ := by field_simp [hε₀.ne']; ring
    have h5 : 32 * ε ^ 2 / ε₀ ≤ ε := by
      rw [div_le_iff₀ hε₀]; nlinarith
    linarith
  -- Pull matched frames back to bases `bp`, `bq` of `Plane`.
  let ep_vec : Fin 2 → E := ![e₁, e₂]
  let eq_vec : Fin 2 → E := ![e₁, e₂']
  have hmem_p : ∀ i : Fin 2, ep_vec i ∈ LinearMap.range (fderiv ℝ Gp zp).toLinearMap := fun i ↦ by
    fin_cases i
    · exact he₁_Tp
    · exact he₂_Tp
  have hmem_q : ∀ i : Fin 2, eq_vec i ∈ LinearMap.range (fderiv ℝ Gq zq).toLinearMap := fun i ↦ by
    fin_cases i
    · exact he₁_Tq
    · exact he₂'_Tq
  let bp_f : Fin 2 → Plane := fun i ↦
    (LinearEquiv.ofInjective (fderiv ℝ Gp zp).toLinearMap hDp_inj).symm ⟨ep_vec i, hmem_p i⟩
  let bq_f : Fin 2 → Plane := fun i ↦
    (LinearEquiv.ofInjective (fderiv ℝ Gq zq).toLinearMap hDq_inj).symm ⟨eq_vec i, hmem_q i⟩
  have hmap_p : ∀ i : Fin 2, fderiv ℝ Gp zp (bp_f i) = ep_vec i := fun i ↦
    congrArg Subtype.val
      ((LinearEquiv.ofInjective (fderiv ℝ Gp zp).toLinearMap hDp_inj).apply_symm_apply _)
  have hmap_q : ∀ i : Fin 2, fderiv ℝ Gq zq (bq_f i) = eq_vec i := fun i ↦
    congrArg Subtype.val
      ((LinearEquiv.ofInjective (fderiv ℝ Gq zq).toLinearMap hDq_inj).apply_symm_apply _)
  have hbp_li : LinearIndependent ℝ bp_f := by
    apply LinearIndependent.of_comp (fderiv ℝ Gp zp).toLinearMap
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hmap_p] using hortho_p.linearIndependent
  have hbq_li : LinearIndependent ℝ bq_f := by
    apply LinearIndependent.of_comp (fderiv ℝ Gq zq).toLinearMap
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, hmap_q] using hortho_q.linearIndependent
  let bp : Module.Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank hbp_li (by simp)
  let bq : Module.Basis (Fin 2) ℝ Plane :=
    basisOfLinearIndependentOfCardEqFinrank hbq_li (by simp)
  have hbp_apply : ∀ i, bp i = bp_f i := fun i ↦ by simp [bp]
  have hbq_apply : ∀ i, bq i = bq_f i := fun i ↦ by simp [bq]
  have hbp_ortho : Orthonormal ℝ (fun i ↦ fderiv ℝ Gp zp (bp i)) := by
    simpa only [hbp_apply, hmap_p] using hortho_p
  have hbq_ortho : Orthonormal ℝ (fun i ↦ fderiv ℝ Gq zq (bq i)) := by
    simpa only [hbq_apply, hmap_q] using hortho_q
  -- Second variation along `(bp i, bq i)`.
  have hsec : ∀ i : Fin 2,
      0 ≤ 2 * ⟪Vp, fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i)⟫_ℝ -
          2 * ⟪Vq, fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)⟫_ℝ +
          2 * ‖ep_vec i - eq_vec i‖ ^ 2 + 4 * ε := by
    intro i
    let ξ := bp i
    let ζ := bq i
    let gp : ℝ → E := fun s ↦ Gp (zp + s • ξ)
    let gq : ℝ → E := fun s ↦ Gq (zq + s • ζ)
    let d : ℝ → E := fun s ↦ gp s - gq s
    let vp : ℝ → E := fun s ↦ fderiv ℝ Gp (zp + s • ξ) ξ
    let vq : ℝ → E := fun s ↦ fderiv ℝ Gq (zq + s • ζ) ζ
    let h : ℝ → ℝ := fun s ↦
      ‖d s‖ ^ 2 + ε * (Real.log (1 + ‖gp s‖ ^ 2) + Real.log (1 + ‖gq s‖ ^ 2))
    have hloc : IsLocalMin h 0 := by
      have ht : Tendsto (fun s : ℝ ↦ (zp + s • ξ, zq + s • ζ)) (𝓝 0) (𝓝 (zp, zq)) :=
        (tendsto_ray_zero_nc zp ξ).prodMk_nhds (tendsto_ray_zero_nc zq ζ)
      exact (ht.eventually hmin_chart).mono fun s hs ↦ by
        simpa only [h, d, gp, gq, ψC, zero_smul, add_zero] using hs
    have hd_ev : ∀ᶠ s : ℝ in 𝓝 0,
        ContDiffAt ℝ 2 Gp (zp + s • ξ) ∧ ContDiffAt ℝ 2 Gq (zq + s • ζ) :=
      ((tendsto_ray_zero_nc zp ξ).eventually (hGp_c.eventually (by simp))).and
        ((tendsto_ray_zero_nc zq ζ).eventually (hGq_c.eventually (by simp)))
    have hgp_d : ∀ s, ContDiffAt ℝ 2 Gp (zp + s • ξ) → HasDerivAt gp (vp s) s := fun s hs ↦
      (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ray_nc zp ξ s)
    have hgq_d : ∀ s, ContDiffAt ℝ 2 Gq (zq + s • ζ) → HasDerivAt gq (vq s) s := fun s hs ↦
      (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ray_nc zq ζ s)
    let term1 : ℝ → ℝ := fun s ↦ 2 * ⟪d s, vp s - vq s⟫_ℝ
    let term2 : ℝ → ℝ := fun s ↦ 2 * ε * (1 + ‖gp s‖ ^ 2)⁻¹ * ⟪gp s, vp s⟫_ℝ
    let term3 : ℝ → ℝ := fun s ↦ 2 * ε * (1 + ‖gq s‖ ^ 2)⁻¹ * ⟪gq s, vq s⟫_ℝ
    have hderiv_s : ∀ s, ContDiffAt ℝ 2 Gp (zp + s • ξ) → ContDiffAt ℝ 2 Gq (zq + s • ζ) →
        HasDerivAt h (term1 s + term2 s + term3 s) s := by
      intro s hps hqs
      have hp1 := hgp_d s hps
      have hq1 := hgq_d s hqs
      have ht := ((hp1.sub hq1).norm_sq).add
        (((hasDerivAt_log_one_add_norm_sq hp1).add (hasDerivAt_log_one_add_norm_sq hq1)).const_mul ε)
      convert ht using 1
      dsimp [term1, term2, term3, d]; ring
    have hderiv_ev : deriv h =ᶠ[𝓝 0] fun s ↦ term1 s + term2 s + term3 s :=
      hd_ev.mono fun s ⟨hps, hqs⟩ ↦ (hderiv_s s hps hqs).deriv
    have hdiff_ev : ∀ᶠ s : ℝ in 𝓝 0, DifferentiableAt ℝ h s :=
      hd_ev.mono fun s ⟨hps, hqs⟩ ↦ (hderiv_s s hps hqs).differentiableAt
    have hgp0 : HasDerivAt gp (vp 0) 0 := hgp_d 0 (by simpa using hGp_c)
    have hgq0 : HasDerivAt gq (vq 0) 0 := hgq_d 0 (by simpa using hGq_c)
    let ap : E := fderiv ℝ (fderiv ℝ Gp) zp ξ ξ
    let aq : E := fderiv ℝ (fderiv ℝ Gq) zq ζ ζ
    have hvp0 : HasDerivAt vp ap 0 := hasDerivAt_fderiv_ray_nc hGp_c
    have hvq0 : HasDerivAt vq aq 0 := hasDerivAt_fderiv_ray_nc hGq_c
    have ht1 : HasDerivAt term1 (2 * ⟪w, ap - aq⟫_ℝ + 2 * ‖ep_vec i - eq_vec i‖ ^ 2) 0 := by
      have hh := ((hgp0.sub hgq0).inner ℝ (hvp0.sub hvq0)).const_mul 2
      have hgp_0 : gp 0 = xp := by simp [gp, hGp_eq]
      have hgq_0 : gq 0 = xq := by simp [gq, hGq_eq]
      have hvp_0 : vp 0 = ep_vec i := by simp [vp, ξ, hbp_apply, hmap_p]
      have hvq_0 : vq 0 = eq_vec i := by simp [vq, ζ, hbq_apply, hmap_q]
      convert hh using 1
      change 2 * ⟪w, ap - aq⟫_ℝ + 2 * ‖ep_vec i - eq_vec i‖ ^ 2 =
        2 * (⟪gp 0 - gq 0, ap - aq⟫_ℝ + ⟪vp 0 - vq 0, vp 0 - vq 0⟫_ℝ)
      rw [hgp_0, hgq_0, hvp_0, hvq_0, real_inner_self_eq_norm_sq]
      dsimp [w]; ring
    have ht2 : HasDerivAt term2
        (2 * ε * αp * (⟪xp, ap⟫_ℝ + ‖ep_vec i‖ ^ 2) - 4 * ε * αp ^ 2 * ⟪xp, ep_vec i⟫_ℝ ^ 2) 0 := by
      have hden : HasDerivAt (fun s ↦ 1 + ‖gp s‖ ^ 2) (2 * ⟪gp 0, vp 0⟫_ℝ) 0 :=
        hgp0.norm_sq.const_add 1
      have hinv : HasDerivAt (fun s ↦ (1 + ‖gp s‖ ^ 2)⁻¹)
          (-(2 * ⟪gp 0, vp 0⟫_ℝ) / (1 + ‖gp 0‖ ^ 2) ^ 2) 0 :=
        hden.inv (by positivity)
      have hfac := (hinv.const_mul (2 * ε)).mul (hgp0.inner ℝ hvp0)
      have hgp_0 : gp 0 = xp := by simp [gp, hGp_eq]
      have hvp_0 : vp 0 = ep_vec i := by simp [vp, ξ, hbp_apply, hmap_p]
      have hval : 2 * ε * (-(2 * ⟪gp 0, vp 0⟫_ℝ) / (1 + ‖gp 0‖ ^ 2) ^ 2) * ⟪gp 0, vp 0⟫_ℝ +
          2 * ε * (1 + ‖gp 0‖ ^ 2)⁻¹ * (⟪gp 0, ap⟫_ℝ + ⟪vp 0, vp 0⟫_ℝ) =
          2 * ε * αp * (⟪xp, ap⟫_ℝ + ‖ep_vec i‖ ^ 2) - 4 * ε * αp ^ 2 * ⟪xp, ep_vec i⟫_ℝ ^ 2 := by
        rw [hgp_0, hvp_0, real_inner_self_eq_norm_sq]
        dsimp [αp]
        field_simp [show (1 + ‖xp‖ ^ 2 : ℝ) ≠ 0 by positivity]
        ring
      exact hval ▸ hfac
    have ht3 : HasDerivAt term3
        (2 * ε * αq * (⟪xq, aq⟫_ℝ + ‖eq_vec i‖ ^ 2) - 4 * ε * αq ^ 2 * ⟪xq, eq_vec i⟫_ℝ ^ 2) 0 := by
      have hden : HasDerivAt (fun s ↦ 1 + ‖gq s‖ ^ 2) (2 * ⟪gq 0, vq 0⟫_ℝ) 0 :=
        hgq0.norm_sq.const_add 1
      have hinv : HasDerivAt (fun s ↦ (1 + ‖gq s‖ ^ 2)⁻¹)
          (-(2 * ⟪gq 0, vq 0⟫_ℝ) / (1 + ‖gq 0‖ ^ 2) ^ 2) 0 :=
        hden.inv (by positivity)
      have hfac := (hinv.const_mul (2 * ε)).mul (hgq0.inner ℝ hvq0)
      have hgq_0 : gq 0 = xq := by simp [gq, hGq_eq]
      have hvq_0 : vq 0 = eq_vec i := by simp [vq, ζ, hbq_apply, hmap_q]
      have hval : 2 * ε * (-(2 * ⟪gq 0, vq 0⟫_ℝ) / (1 + ‖gq 0‖ ^ 2) ^ 2) * ⟪gq 0, vq 0⟫_ℝ +
          2 * ε * (1 + ‖gq 0‖ ^ 2)⁻¹ * (⟪gq 0, aq⟫_ℝ + ⟪vq 0, vq 0⟫_ℝ) =
          2 * ε * αq * (⟪xq, aq⟫_ℝ + ‖eq_vec i‖ ^ 2) - 4 * ε * αq ^ 2 * ⟪xq, eq_vec i⟫_ℝ ^ 2 := by
        rw [hgq_0, hvq_0, real_inner_self_eq_norm_sq]
        dsimp [αq]
        field_simp [show (1 + ‖xq‖ ^ 2 : ℝ) ≠ 0 by positivity]
        ring
      exact hval ▸ hfac
    have h2 : HasDerivAt (deriv h) _ 0 := ((ht1.add ht2).add ht3).congr_of_eventuallyEq hderiv_ev
    have hnn := second_deriv_nonneg_of_isLocalMin_nc hloc hdiff_ev h2
    have hnep : ‖ep_vec i‖ = 1 := hortho_p.1 i
    have hneq : ‖eq_vec i‖ = 1 := hortho_q.1 i
    have hrearr : 2 * ⟪w, ap - aq⟫_ℝ + 2 * ‖ep_vec i - eq_vec i‖ ^ 2 +
        (2 * ε * αp * (⟪xp, ap⟫_ℝ + ‖ep_vec i‖ ^ 2) - 4 * ε * αp ^ 2 * ⟪xp, ep_vec i⟫_ℝ ^ 2) +
        (2 * ε * αq * (⟪xq, aq⟫_ℝ + ‖eq_vec i‖ ^ 2) - 4 * ε * αq ^ 2 * ⟪xq, eq_vec i⟫_ℝ ^ 2) =
        2 * ⟪Vp, ap⟫_ℝ - 2 * ⟪Vq, aq⟫_ℝ + 2 * ‖ep_vec i - eq_vec i‖ ^ 2 +
        2 * ε * αp + 2 * ε * αq -
        4 * ε * αp ^ 2 * ⟪xp, ep_vec i⟫_ℝ ^ 2 - 4 * ε * αq ^ 2 * ⟪xq, eq_vec i⟫_ℝ ^ 2 := by
      rw [hnep, hneq, inner_sub_right]
      have h1 : ⟪Vp, ap⟫_ℝ = ⟪w, ap⟫_ℝ + ε * αp * ⟪xp, ap⟫_ℝ := by
        change ⟪w + (ε * αp) • xp, ap⟫_ℝ = _
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have h2 : ⟪Vq, aq⟫_ℝ = ⟪w, aq⟫_ℝ - ε * αq * ⟪xq, aq⟫_ℝ := by
        change ⟪w - (ε * αq) • xq, aq⟫_ℝ = _
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rw [h1, h2]
      ring
    rw [hrearr] at hnn
    have hsq1 : 0 ≤ 4 * ε * αp ^ 2 * ⟪xp, ep_vec i⟫_ℝ ^ 2 := by positivity
    have hsq2 : 0 ≤ 4 * ε * αq ^ 2 * ⟪xq, eq_vec i⟫_ℝ ^ 2 := by positivity
    nlinarith
  -- Sum over `i : Fin 2` and project onto `Tpᗮ` and `Tqᗮ`.
  have hspan_p : Submodule.span ℝ (range (fun i ↦ fderiv ℝ Gp zp (bp i))) = Tp := by
    rw [Set.range_comp' (fderiv ℝ Gp zp) bp]
    change Submodule.span ℝ ((fderiv ℝ Gp zp).toLinearMap '' range bp) = Tp
    rw [← Submodule.map_span, bp.span_eq, Submodule.map_top]
  have hspan_q : Submodule.span ℝ (range (fun i ↦ fderiv ℝ Gq zq (bq i))) = Tq := by
    rw [Set.range_comp' (fderiv ℝ Gq zq) bq]
    change Submodule.span ℝ ((fderiv ℝ Gq zq).toLinearMap '' range bq) = Tq
    rw [← Submodule.map_span, bq.span_eq, Submodule.map_top]
  have hsum_sec : 0 ≤ ∑ i : Fin 2,
      (2 * ⟪Vp, chartNormalHessian Gp zp bp (bp i) (bp i)⟫_ℝ -
        2 * ⟪Vq, chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ +
        2 * ‖ep_vec i - eq_vec i‖ ^ 2 + 4 * ε) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hp_proj : ⟪Vp, chartNormalHessian Gp zp bp (bp i) (bp i)⟫_ℝ =
        ⟪Vp, fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i)⟫_ℝ := by
      let v := fderiv ℝ (fderiv ℝ Gp) zp (bp i) (bp i)
      change ⟪Vp, (Submodule.span ℝ (range (fun j ↦ fderiv ℝ Gp zp (bp j))))ᗮ.starProjection v⟫_ℝ = ⟪Vp, v⟫_ℝ
      rw [hspan_p]
      have hdecomp : Tp.starProjection v + Tpᗮ.starProjection v = v :=
        Submodule.starProjection_add_starProjection_orthogonal v
      have horth : ⟪Vp, Tp.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hVp_Tp (Tp.starProjection v) (Tp.starProjection_apply_mem v)
      have := congrArg (fun x ↦ ⟪Vp, x⟫_ℝ) hdecomp
      rw [inner_add_right, horth, zero_add] at this
      exact this
    have hq_proj : ⟪Vq, chartNormalHessian Gq zq bq (bq i) (bq i)⟫_ℝ =
        ⟪Vq, fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)⟫_ℝ := by
      let v := fderiv ℝ (fderiv ℝ Gq) zq (bq i) (bq i)
      change ⟪Vq, (Submodule.span ℝ (range (fun j ↦ fderiv ℝ Gq zq (bq j))))ᗮ.starProjection v⟫_ℝ = ⟪Vq, v⟫_ℝ
      rw [hspan_q]
      have hdecomp : Tq.starProjection v + Tqᗮ.starProjection v = v :=
        Submodule.starProjection_add_starProjection_orthogonal v
      have horth : ⟪Vq, Tq.starProjection v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hVq_Tq (Tq.starProjection v) (Tq.starProjection_apply_mem v)
      have := congrArg (fun x ↦ ⟪Vq, x⟫_ℝ) hdecomp
      rw [inner_add_right, horth, zero_add] at this
      exact this
    rw [hp_proj, hq_proj]
    exact hsec i
  have hBasis : frame = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext i; fin_cases i <;> simp
  have hHp : materialImmersionMeanCurvature f p = ∑ i : Fin 2, chartNormalHessian Gp zp bp (bp i) (bp i) := by
    change chartMeanCurvatureVector Gp frame zp = _
    rw [hBasis]
    exact chartMeanCurvatureVector_eq_sum_orthonormal Gp (Module.Basis.finTwoProd ℝ) bp zp hbp_ortho
  have hHq : materialImmersionMeanCurvature f q = ∑ i : Fin 2, chartNormalHessian Gq zq bq (bq i) (bq i) := by
    change chartMeanCurvatureVector Gq frame zq = _
    rw [hBasis]
    exact chartMeanCurvatureVector_eq_sum_orthonormal Gq (Module.Basis.finTwoProd ℝ) bq zq hbq_ortho
  rw [Fin.sum_univ_two] at hsum_sec
  have hsum_H :
      (2 * ⟪Vp, chartNormalHessian Gp zp bp (bp 0) (bp 0)⟫_ℝ -
        2 * ⟪Vq, chartNormalHessian Gq zq bq (bq 0) (bq 0)⟫_ℝ) +
      (2 * ⟪Vp, chartNormalHessian Gp zp bp (bp 1) (bp 1)⟫_ℝ -
        2 * ⟪Vq, chartNormalHessian Gq zq bq (bq 1) (bq 1)⟫_ℝ) =
      2 * ⟪Vp, materialImmersionMeanCurvature f p⟫_ℝ -
        2 * ⟪Vq, materialImmersionMeanCurvature f q⟫_ℝ := by
    rw [hHp, hHq, Fin.sum_univ_two, Fin.sum_univ_two, inner_add_right, inner_add_right]
    ring
  have hdiff0 : ep_vec 0 - eq_vec 0 = 0 := by simp [ep_vec, eq_vec]
  have hdiff1 : ep_vec 1 - eq_vec 1 = e₂ - e₂' := by simp [ep_vec, eq_vec]
  rw [hdiff0, hdiff1, norm_zero] at hsum_sec
  have hVp_eq : Vp = f p - f q + (ε * (1 + ‖f p‖ ^ 2)⁻¹) • f p := rfl
  have hVq_eq : Vq = f p - f q - (ε * (1 + ‖f q‖ ^ 2)⁻¹) • f q := rfl
  rw [hVp_eq, hVq_eq] at hsum_H
  linarith

end NoncompactHelpers

section MainTheorems

/-- Preservation of embeddedness along a noncompact smooth mean curvature flow
in `ℝ³` assuming uniform separation at infinity on each compact time interval
`[0, T₁] ⊂ [0, T)`. -/
public theorem noncompact_mcf_preserves_embeddedness_of_separation_at_infinity
    (hdim : Module.finrank ℝ E = 3)
    {F : ℝ × M → E} {T : ℝ}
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
        0 < δ_collar ∧ (∀ s ∈ Icc 0 T₁, ∀ q ∈ frontier U_innerᶜ, δ_collar ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2) ∧
        0 < δ_inf ∧ (∀ s ∈ Icc 0 T₁, ∀ q ∈ U_innerᶜ,
          (R_inf ≤ ‖F (s, q.1)‖ ∨ R_inf ≤ ‖F (s, q.2)‖) →
          δ_inf ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2)) :
    ∀ t ∈ Ico 0 T, Injective (fun x ↦ F (t, x)) ∧ Topology.IsClosedEmbedding (fun x ↦ F (t, x)) := by
  intro T₁ hT₁
  obtain ⟨hProp, U_diag, U_inner, δ₀, δ_collar, R_inf, δ_inf,
    _, hUi_open, _, hcl_sub, hU_inj,
    hδ₀_pos, hδ₀, hδc_pos, hδc, hδinf_pos, hδinf⟩ := hSep T₁ hT₁
  have hslice_cont : Continuous (fun x : M ↦ F (T₁, x)) :=
    (contMDiffOn_univ.mp (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ ↦ ⟨hT₁, mem_univ _⟩))).continuous
  have hslice_proper : IsProperMap (fun x : M ↦ F (T₁, x)) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hslice_cont, fun B hB ↦ ?_⟩
    have hcomp := hProp.isCompact_preimage hB
    have hsub_eq : (fun x : M ↦ F (T₁, x)) ⁻¹' B =
        Prod.snd '' (((fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) ⁻¹' B) ∩
          ({⟨T₁, hT₁.1, le_rfl⟩} ×ˢ univ)) := by
      ext x; constructor
      · intro hx; exact ⟨(⟨T₁, hT₁.1, le_rfl⟩, x), ⟨hx, rfl, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨⟨s, hs⟩, y⟩, ⟨hy, hs_eq, _⟩, rfl⟩
        have : s = T₁ := congrArg Subtype.val hs_eq
        subst this; exact hy
    rw [hsub_eq]
    exact (hcomp.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
  suffices hInj : Injective (fun x : M ↦ F (T₁, x)) from
    ⟨hInj, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hslice_cont hInj hslice_proper.isClosedMap⟩
  by_cases hT₁0 : T₁ = 0
  · subst hT₁0; exact hInj0
  have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁.1 (Ne.symm hT₁0)
  by_contra hNotInj
  obtain ⟨p₁, q₁, heq₁, hne₁⟩ := Function.not_injective_iff.mp hNotInj
  let K_off : Set (M × M) := U_innerᶜ
  have hKoff_closed : IsClosed K_off := hUi_open.isClosed_compl
  have hpq₁_K : (p₁, q₁) ∈ K_off := fun hmem ↦
    hU_inj T₁ ⟨hT₁_pos.le, le_rfl⟩ (p₁, q₁) (hcl_sub (subset_closure hmem)) hne₁ heq₁
  -- Compact box containing all pairs with separation `< δ_inf ^ 2`.
  let B_inf : Set M := Prod.snd '' ((fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) ⁻¹' Metric.closedBall 0 R_inf)
  have hBinf_comp : IsCompact B_inf :=
    (hProp.isCompact_preimage (isCompact_closedBall 0 R_inf)).image continuous_snd
  let K_box : Set (M × M) := (B_inf ×ˢ B_inf) ∩ K_off
  have hKbox_comp : IsCompact K_box := (hBinf_comp.prod hBinf_comp).inter_right hKoff_closed
  have hpq₁_box : (p₁, q₁) ∈ K_box := by
    refine ⟨⟨?_, ?_⟩, hpq₁_K⟩ <;>
    · by_contra hnot
      have hgt : R_inf < ‖F (T₁, p₁)‖ ∨ R_inf < ‖F (T₁, q₁)‖ := by
        by_contra! hle
        exact hnot ⟨(⟨T₁, hT₁_pos.le, le_rfl⟩, _), by
          rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
          first | exact hle.1 | exact hle.2, rfl⟩
      have hge := hδinf T₁ ⟨hT₁_pos.le, le_rfl⟩ (p₁, q₁) hpq₁_K (hgt.imp le_of_lt le_of_lt)
      rw [heq₁, sub_self, norm_zero] at hge
      nlinarith [sq_pos_of_pos hδinf_pos]
  let dSq : ℝ → M × M → ℝ := fun t q ↦ ‖F (t, q.1) - F (t, q.2)‖ ^ 2
  have hdSq_cont : ContinuousOn (fun p : ℝ × (M × M) ↦ dSq p.1 p.2) (Icc 0 T₁ ×ˢ univ) := by
    have hFcont : ContinuousOn F (Icc 0 T₁ ×ˢ univ) :=
      hF.continuousOn.mono (prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hT₁.2⟩) Subset.rfl)
    have h1 : ContinuousOn (fun p : ℝ × (M × M) ↦ F (p.1, p.2.1)) (Icc 0 T₁ ×ˢ univ) :=
      hFcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    have h2 : ContinuousOn (fun p : ℝ × (M × M) ↦ F (p.1, p.2.2)) (Icc 0 T₁ ×ˢ univ) :=
      hFcont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    exact (h1.sub h2).norm.pow 2
  let ε₀ : ℝ := min (min (δ₀ ^ 2) (δ_collar ^ 2)) (δ_inf ^ 2) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (lt_min (lt_min (sq_pos_of_pos hδ₀_pos) (sq_pos_of_pos hδc_pos)) (sq_pos_of_pos hδinf_pos))
  have hε₀_δ₀ : ε₀ < δ₀ ^ 2 := by
    have h1 : ε₀ ≤ δ₀ ^ 2 / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hε₀_δc : ε₀ < δ_collar ^ 2 := by
    have h1 : ε₀ ≤ δ_collar ^ 2 / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  have hε₀_δinf : ε₀ < δ_inf ^ 2 := by
    have h1 : ε₀ ≤ δ_inf ^ 2 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let η : ℝ := ε₀ / (2 * T₁)
  have hη_pos : 0 < η := div_pos hε₀_pos (by positivity)
  have hηT₁ : η * T₁ = ε₀ / 2 := by dsimp [η]; field_simp [hT₁_pos.ne']
  let φ_fn : ℝ × (M × M) → ℝ := fun p ↦ dSq p.1 p.2 + η * p.1
  have hφ_cont : ContinuousOn φ_fn (Icc 0 T₁ ×ˢ K_box) :=
    (hdSq_cont.mono (prod_mono Subset.rfl (subset_univ _))).add
      (continuousOn_const.mul continuousOn_fst)
  let A_set : Set ℝ := Prod.fst '' ((Icc 0 T₁ ×ˢ K_box) ∩ φ_fn ⁻¹' Iic ε₀)
  have hA_comp : IsCompact A_set :=
    ((isCompact_Icc.prod hKbox_comp).of_isClosed_subset
      (hφ_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod hKbox_comp.isClosed) isClosed_Iic)
      inter_subset_left).image continuous_fst
  have hA_ne : A_set.Nonempty :=
    ⟨T₁, (T₁, (p₁, q₁)), ⟨⟨⟨hT₁_pos.le, le_rfl⟩, hpq₁_box⟩, by
      show dSq T₁ (p₁, q₁) + η * T₁ ≤ ε₀
      simp [dSq, heq₁, hηT₁]; linarith⟩, rfl⟩
  let tstar : ℝ := sInf A_set
  have htstar_A : tstar ∈ A_set := hA_comp.isClosed.csInf_mem hA_ne hA_comp.bddBelow
  obtain ⟨⟨_, ⟨pstar, qstar⟩⟩, ⟨⟨htstar_Icc, hpq_box⟩, hφ_le⟩, htstar_eq⟩ := htstar_A
  dsimp only at htstar_eq
  subst htstar_eq
  have hgt_before : ∀ t ∈ Ico 0 tstar, ∀ r ∈ K_off, ε₀ < dSq t r + η * t := by
    intro t ht r hr
    by_contra! hle
    have ht_Icc : t ∈ Icc 0 T₁ := ⟨ht.1, ht.2.le.trans htstar_Icc.2⟩
    have hr_box : r ∈ K_box := by
      refine ⟨⟨?_, ?_⟩, hr⟩ <;>
      · by_contra hnot
        have hgt : R_inf < ‖F (t, r.1)‖ ∨ R_inf < ‖F (t, r.2)‖ := by
          by_contra! hle'
          exact hnot ⟨(⟨t, ht_Icc⟩, _), by
            rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
            first | exact hle'.1 | exact hle'.2, rfl⟩
        have hge := hδinf t ht_Icc r hr (hgt.imp le_of_lt le_of_lt)
        linarith [mul_nonneg hη_pos.le ht.1]
    have htA : t ∈ A_set := ⟨(t, r), ⟨⟨ht_Icc, hr_box⟩, hle⟩, rfl⟩
    have := csInf_le hA_comp.bddBelow htA
    linarith [ht.2]
  have htstar_pos : 0 < tstar := by
    refine lt_of_le_of_ne htstar_Icc.1 fun h0 ↦ ?_
    have h1 : dSq 0 (pstar, qstar) + η * 0 ≤ ε₀ := by simpa [φ_fn, ← h0] using hφ_le
    have h2 : δ₀ ^ 2 ≤ dSq 0 (pstar, qstar) := hδ₀ (pstar, qstar) hpq_box.2
    linarith
  have htstar_oo : tstar ∈ Ioo 0 T := ⟨htstar_pos, lt_of_le_of_lt htstar_Icc.2 hT₁.2⟩
  have hφ_eq : dSq tstar (pstar, qstar) + η * tstar = ε₀ := by
    refine le_antisymm hφ_le ?_
    have hlim : Tendsto (fun t ↦ dSq t (pstar, qstar) + η * t) (𝓝[Ico 0 tstar] tstar)
        (𝓝 (dSq tstar (pstar, qstar) + η * tstar)) := by
      have hc : ContinuousOn (fun t ↦ dSq t (pstar, qstar) + η * t) (Icc 0 T₁) :=
        ((hdSq_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hs ↦ ⟨hs, mem_univ _⟩).add (continuousOn_const.mul continuousOn_id))
      exact (hc tstar htstar_Icc).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans htstar_Icc.2⟩
    have hnb : (𝓝[Ico 0 tstar] tstar).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico htstar_pos.ne]; exact ⟨htstar_pos.le, le_rfl⟩)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ (hgt_before t ht (pstar, qstar) hpq_box.2).le)
  have hmin_tstar : ∀ r ∈ K_off, dSq tstar (pstar, qstar) ≤ dSq tstar r := by
    intro r hr
    by_contra! hlt
    have hφ_r_lt : dSq tstar r + η * tstar < ε₀ := by linarith
    have hc : ContinuousOn (fun t ↦ dSq t r + η * t) (Icc 0 T₁) :=
      (hdSq_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hs, mem_univ _⟩).add (continuousOn_const.mul continuousOn_id)
    have hlim : Tendsto (fun t ↦ dSq t r + η * t) (𝓝[Ico 0 tstar] tstar) (𝓝 (dSq tstar r + η * tstar)) :=
      (hc tstar htstar_Icc).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans htstar_Icc.2⟩
    have hnb : (𝓝[Ico 0 tstar] tstar).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico htstar_pos.ne]; exact ⟨htstar_pos.le, le_rfl⟩)
    obtain ⟨t, ht_lt, ht_mem⟩ := ((hlim.eventually (gt_mem_nhds hφ_r_lt)).and self_mem_nhdsWithin).exists
    linarith [hgt_before t ht_mem r hr]
  have hpq_int : (pstar, qstar) ∈ interior K_off := by
    by_contra hnot
    have hfr : (pstar, qstar) ∈ frontier K_off := ⟨subset_closure hpq_box.2, hnot⟩
    linarith [hδc tstar htstar_Icc (pstar, qstar) hfr, mul_pos hη_pos htstar_pos]
  have hw_ne : F (tstar, pstar) - F (tstar, qstar) ≠ 0 := by
    intro h0
    have hd0 : dSq tstar (pstar, qstar) = 0 := by simp [dSq, h0]
    have h2 : η * tstar ≤ η * T₁ := mul_le_mul_of_nonneg_left htstar_Icc.2 hη_pos.le
    linarith
  have hslice_smooth : ContMDiff IP 𝓘(ℝ, E) ∞ (fun w : M ↦ F (tstar, w)) :=
    contMDiffOn_univ.mp (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ ↦ ⟨⟨htstar_oo.1.le, htstar_oo.2⟩, mem_univ _⟩))
  have hspatial := inner_meanCurvature_sub_nonneg_of_dist_min_nc hdim hslice_smooth
    (hImm tstar ⟨htstar_oo.1.le, htstar_oo.2⟩) hpq_int hmin_tstar hw_ne
  let φ_t : ℝ → ℝ := fun t ↦ dSq t (pstar, qstar) + η * t
  have hφ_deriv : HasDerivAt φ_t
      (2 * ⟪F (tstar, pstar) - F (tstar, qstar),
        materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) pstar -
        materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) qstar⟫_ℝ + η) tstar := by
    have hdiff := (hFlow tstar htstar_oo pstar).sub (hFlow tstar htstar_oo qstar)
    exact hdiff.norm_sq.add (by simpa using (hasDerivAt_id tstar).const_mul η)
  have hφ_le_0 := deriv_nonpos_of_gt_on_Ico htstar_pos hφ_deriv hφ_eq
    (fun t ht ↦ hgt_before t ht (pstar, qstar) hpq_box.2)
  linarith

/-- Preservation of embeddedness along a noncompact smooth mean curvature flow
in `ℝ³` with bounded velocity on every compact time interval `[0, T₁] ⊂ [0, T)`,
using the coercive logarithmic barrier
`Φ_ε(t, p, q) = ‖F(t, p) - F(t, q)‖² + ε * (log (1 + ‖F(t, p)‖²) + log (1 + ‖F(t, q)‖²)) + 12 * ε * t`. -/
public theorem noncompact_mcf_preserves_embeddedness
    (hdim : Module.finrank ℝ E = 3)
    {F : ℝ × M → E} {T : ℝ}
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
        0 < δ_collar ∧ (∀ s ∈ Icc 0 T₁, ∀ q ∈ frontier U_innerᶜ, δ_collar ^ 2 ≤ ‖F (s, q.1) - F (s, q.2)‖ ^ 2)) :
    ∀ t ∈ Ico 0 T, Injective (fun x ↦ F (t, x)) ∧ Topology.IsClosedEmbedding (fun x ↦ F (t, x)) := by
  intro T₁ hT₁
  obtain ⟨C_H, U_diag, U_inner, δ₀, δ_collar, hC_H_nn, hH_bd,
    _, hUi_open, _, hcl_sub, hU_inj,
    hδ₀_pos, hδ₀, hδc_pos, hδc⟩ := hData T₁ hT₁
  have hFcont : ContinuousOn F (Icc 0 T₁ ×ˢ univ) :=
    hF.continuousOn.mono (prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hT₁.2⟩) Subset.rfl)
  -- Step 1: Drift bound `‖F(s, x) - F(0, x)‖ ≤ C_H * T₁` and slicewise properness.
  have hdrift : ∀ s ∈ Icc 0 T₁, ∀ x : M, ‖F (s, x) - F (0, x)‖ ≤ C_H * T₁ := fun s hs x ↦ by
    have hcx : ContinuousOn (fun u : ℝ ↦ F (u, x)) (Icc 0 T₁) :=
      hFcont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hu ↦ ⟨hu, mem_univ _⟩
    have h1 := norm_sub_zero_le_of_velocity_bound hT₁.1 hC_H_nn hcx
      (fun u hu ↦ ⟨_, hFlow u ⟨hu.1, lt_of_lt_of_le hu.2 (le_of_lt hT₁.2)⟩ x, hH_bd u hu x⟩) s hs
    exact h1.trans (mul_le_mul_of_nonneg_left hs.2 hC_H_nn)
  have hProp_prod : IsProperMap (fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) :=
    isProperMap_prod_of_drift_bound (mul_nonneg hC_H_nn hT₁.1) hFcont hProp0 hdrift
  have hslice_cont : Continuous (fun x : M ↦ F (T₁, x)) :=
    (contMDiffOn_univ.mp (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ ↦ ⟨hT₁, mem_univ _⟩))).continuous
  have hslice_proper : IsProperMap (fun x : M ↦ F (T₁, x)) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hslice_cont, fun B hB ↦ ?_⟩
    have hcomp := hProp_prod.isCompact_preimage hB
    have hsub_eq : (fun x : M ↦ F (T₁, x)) ⁻¹' B =
        Prod.snd '' (((fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) ⁻¹' B) ∩
          ({⟨T₁, hT₁.1, le_rfl⟩} ×ˢ univ)) := by
      ext x; constructor
      · intro hx; exact ⟨(⟨T₁, hT₁.1, le_rfl⟩, x), ⟨hx, rfl, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨⟨s, hs⟩, y⟩, ⟨hy, hs_eq, _⟩, rfl⟩
        have : s = T₁ := congrArg Subtype.val hs_eq
        subst this; exact hy
    rw [hsub_eq]
    exact (hcomp.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
  suffices hInj : Injective (fun x : M ↦ F (T₁, x)) from
    ⟨hInj, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hslice_cont hInj hslice_proper.isClosedMap⟩
  by_cases hT₁0 : T₁ = 0
  · subst hT₁0; exact hInj0
  have hT₁_pos : 0 < T₁ := lt_of_le_of_ne hT₁.1 (Ne.symm hT₁0)
  by_contra hNotInj
  obtain ⟨p₁, q₁, heq₁, hne₁⟩ := Function.not_injective_iff.mp hNotInj
  let K_off : Set (M × M) := U_innerᶜ
  have hKoff_closed : IsClosed K_off := hUi_open.isClosed_compl
  have hpq₁_K : (p₁, q₁) ∈ K_off := fun hmem ↦
    hU_inj T₁ ⟨hT₁_pos.le, le_rfl⟩ (p₁, q₁) (hcl_sub (subset_closure hmem)) hne₁ heq₁
  have hKoff_ne : K_off.Nonempty := ⟨(p₁, q₁), hpq₁_K⟩
  -- Step 2: Uniform Lipschitz continuity of `d_inf(t) = sInf {‖F(t, p) - F(t, q)‖ | (p, q) ∈ K_off}`
  -- and continuity of `m(t) = d_inf(t)²` on `[0, T₁]`.
  let d_fn : ℝ → M × M → ℝ := fun t q ↦ ‖F (t, q.1) - F (t, q.2)‖
  let dSq : ℝ → M × M → ℝ := fun t q ↦ ‖F (t, q.1) - F (t, q.2)‖ ^ 2
  let d_inf : ℝ → ℝ := fun t ↦ sInf (d_fn t '' K_off)
  let m : ℝ → ℝ := fun t ↦ (d_inf t) ^ 2
  have hdrift_pair : ∀ s ∈ Icc 0 T₁, ∀ t ∈ Icc 0 T₁, ∀ x : M,
      ‖F (s, x) - F (t, x)‖ ≤ C_H * |s - t| := by
    intro s hs t ht x
    have hcx : ContinuousOn (fun u : ℝ ↦ F (u, x)) (Icc 0 T₁) :=
      hFcont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hu ↦ ⟨hu, mem_univ _⟩
    have hseg : ∀ a b : ℝ, a ∈ Icc 0 T₁ → b ∈ Icc 0 T₁ → a ≤ b →
        ‖F (b, x) - F (a, x)‖ ≤ C_H * (b - a) := by
      intro a b ha hb hab
      by_cases hab_eq : a = b
      · subst hab_eq; simp
      have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
      have hsub : ∀ δ ∈ Ioo (0 : ℝ) ((b - a) / 2),
          ‖F (b - δ, x) - F (a + δ, x)‖ ≤ C_H * ((b - a) - 2 * δ) := by
        intro δ hδ
        have hbnd := (convex_Icc (a + δ) (b - δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u ↦ F (u, x)) (f' := fun u ↦ deriv (fun v ↦ F (v, x)) u) (C := C_H)
          (fun u hu ↦ by
            have hu_oo : u ∈ Ioo 0 T₁ := ⟨by linarith [ha.1, hδ.1, hu.1], by linarith [hb.2, hδ.1, hu.2]⟩
            have hv := hFlow u ⟨hu_oo.1, lt_of_lt_of_le hu_oo.2 hT₁.2.le⟩ x
            rw [hv.deriv]; exact hv.hasDerivWithinAt)
          (fun u hu ↦ by
            have hu_oo : u ∈ Ioo 0 T₁ := ⟨by linarith [ha.1, hδ.1, hu.1], by linarith [hb.2, hδ.1, hu.2]⟩
            rw [(hFlow u ⟨hu_oo.1, lt_of_lt_of_le hu_oo.2 hT₁.2.le⟩ x).deriv]
            exact hH_bd u hu_oo x)
          ⟨le_rfl, by linarith [hδ.2]⟩ ⟨by linarith [hδ.2], le_rfl⟩
        have hnorm : ‖(b - δ) - (a + δ)‖ = (b - a) - 2 * δ := by
          rw [Real.norm_of_nonneg (by linarith [hδ.2])]; ring
        rwa [hnorm] at hbnd
      have hL : Tendsto (fun δ : ℝ ↦ ‖F (b - δ, x) - F (a + δ, x)‖) (𝓝[>] 0)
          (𝓝 ‖F (b, x) - F (a, x)‖) := by
        have h1 : Tendsto (fun δ : ℝ ↦ F (b - δ, x)) (𝓝[>] 0) (𝓝 (F (b, x))) :=
          (hcx b hb).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (tendsto_const_nhds (x := b)).sub ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds))
            (by filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hab_lt))] with δ hδ
                exact ⟨by linarith [ha.1, hδ.2], by linarith [hb.2, hδ.1]⟩))
        have h2 : Tendsto (fun δ : ℝ ↦ F (a + δ, x)) (𝓝[>] 0) (𝓝 (F (a, x))) :=
          (hcx a ha).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (tendsto_const_nhds (x := a)).add ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds))
            (by filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hab_lt))] with δ hδ
                exact ⟨by linarith [ha.1, hδ.1], by linarith [hb.2, hδ.2]⟩))
        exact (h1.sub h2).norm
      have hR : Tendsto (fun δ : ℝ ↦ C_H * ((b - a) - 2 * δ)) (𝓝[>] 0) (𝓝 (C_H * (b - a))) := by
        have hc : Continuous (fun δ : ℝ ↦ C_H * ((b - a) - 2 * δ)) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hL hR
        (by filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr hab_lt))] with δ hδ; exact hsub δ hδ)
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hseg s t hs ht hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hseg t s ht hs hts
  have hdinf_lip : ∀ s ∈ Icc 0 T₁, ∀ t ∈ Icc 0 T₁, |d_inf s - d_inf t| ≤ 2 * C_H * |s - t| := by
    intro s hs t ht
    have hbdd : ∀ u, BddBelow (d_fn u '' K_off) := fun u ↦ ⟨0, by rintro _ ⟨q, _, rfl⟩; exact norm_nonneg _⟩
    have hle_dir : ∀ u ∈ Icc 0 T₁, ∀ v ∈ Icc 0 T₁, d_inf u ≤ d_inf v + 2 * C_H * |u - v| := by
      intro u hu v hv
      have : d_inf u - 2 * C_H * |u - v| ≤ d_inf v := by
        refine le_csInf (hKoff_ne.image (d_fn v)) ?_
        rintro _ ⟨q, hq, rfl⟩
        have h1 : d_inf u ≤ d_fn u q := csInf_le (hbdd u) ⟨q, hq, rfl⟩
        have h2 : d_fn u q ≤ d_fn v q + 2 * C_H * |u - v| := by
          dsimp [d_fn]
          have htri : ‖F (u, q.1) - F (u, q.2)‖ ≤
              ‖F (v, q.1) - F (v, q.2)‖ + ‖F (u, q.1) - F (v, q.1)‖ + ‖F (u, q.2) - F (v, q.2)‖ := by
            calc ‖F (u, q.1) - F (u, q.2)‖
                = ‖(F (v, q.1) - F (v, q.2)) + (F (u, q.1) - F (v, q.1)) - (F (u, q.2) - F (v, q.2))‖ := by abel_nf
              _ ≤ ‖(F (v, q.1) - F (v, q.2)) + (F (u, q.1) - F (v, q.1))‖ + ‖F (u, q.2) - F (v, q.2)‖ := norm_sub_le _ _
              _ ≤ _ := by linarith [norm_add_le (F (v, q.1) - F (v, q.2)) (F (u, q.1) - F (v, q.1))]
          linarith [hdrift_pair u hu v hv q.1, hdrift_pair u hu v hv q.2]
        linarith
      linarith
    rw [abs_le]
    exact ⟨by rw [abs_sub_comm]; linarith [hle_dir t ht s hs], by linarith [hle_dir s hs t ht]⟩
  have hdinf_cont : ContinuousOn d_inf (Icc 0 T₁) := by
    intro t ht
    refine Metric.continuousWithinAt_iff.mpr fun δ hδ ↦ ?_
    refine ⟨δ / (2 * C_H + 1), div_pos hδ (by linarith), fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    calc |d_inf s - d_inf t| ≤ 2 * C_H * |s - t| := hdinf_lip s hs t ht
      _ ≤ (2 * C_H + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
      _ < (2 * C_H + 1) * (δ / (2 * C_H + 1)) := by gcongr
      _ = δ := by field_simp [show (2 * C_H + 1 : ℝ) ≠ 0 by linarith]
  have hm_cont : ContinuousOn m (Icc 0 T₁) := hdinf_cont.pow 2
  have hdinf_nn : ∀ t, 0 ≤ d_inf t := fun t ↦
    le_csInf (hKoff_ne.image (d_fn t)) (by rintro _ ⟨q, _, rfl⟩; exact norm_nonneg _)
  have hm_le_dSq : ∀ t, ∀ q ∈ K_off, m t ≤ dSq t q := fun t q hq ↦
    pow_le_pow_left₀ (hdinf_nn t) (csInf_le ⟨0, by rintro _ ⟨r, _, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq, rfl⟩) 2
  let ε₀ : ℝ := min (δ₀ ^ 2) (δ_collar ^ 2) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (lt_min (sq_pos_of_pos hδ₀_pos) (sq_pos_of_pos hδc_pos))
  have hε₀_δ₀ : ε₀ < δ₀ ^ 2 := by
    have h1 : ε₀ ≤ δ₀ ^ 2 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hε₀_δc : ε₀ < δ_collar ^ 2 := by
    have h1 : ε₀ ≤ δ_collar ^ 2 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hm0_ge : δ₀ ^ 2 ≤ m 0 := by
    have h1 : δ₀ ≤ d_inf 0 := le_csInf (hKoff_ne.image (d_fn 0)) fun _ ⟨q, hq, h⟩ ↦ by
      rw [← h]; dsimp [d_fn]; nlinarith [hδ₀ q hq, norm_nonneg (F (0, q.1) - F (0, q.2)), hδ₀_pos]
    exact pow_le_pow_left₀ hδ₀_pos.le h1 2
  have hmT1_zero : m T₁ = 0 := by
    have hle : m T₁ ≤ dSq T₁ (p₁, q₁) := hm_le_dSq T₁ (p₁, q₁) hpq₁_K
    have hd0 : dSq T₁ (p₁, q₁) = 0 := by simp [dSq, heq₁]
    exact le_antisymm (hle.trans_eq hd0) (sq_nonneg _)
  let A₀ : Set ℝ := {t ∈ Icc 0 T₁ | m t ≤ ε₀ / 2}
  have hA₀_closed : IsClosed A₀ := hm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA₀_ne : A₀.Nonempty := ⟨T₁, ⟨hT₁_pos.le, le_rfl⟩, by rw [hmT1_zero]; linarith⟩
  have hA₀_bdd : BddBelow A₀ := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf A₀
  have ht₀_A : t₀ ∈ A₀ := hA₀_closed.csInf_mem hA₀_ne hA₀_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_A.1.1 fun h0 ↦ by
    have : m 0 ≤ ε₀ / 2 := h0 ▸ ht₀_A.2; linarith
  have hm_gt_before : ∀ t ∈ Ico 0 t₀, ε₀ / 2 < m t := fun t ht ↦ by
    by_contra! hle
    have := csInf_le hA₀_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_A.1.2⟩, hle⟩
    linarith [ht.2]
  have hm_t₀_eq : m t₀ = ε₀ / 2 := by
    refine le_antisymm ht₀_A.2 ?_
    have hlim : Tendsto m (𝓝[Ico 0 t₀] t₀) (𝓝 (m t₀)) :=
      (hm_cont t₀ ht₀_A.1).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans ht₀_A.1.2⟩
    have hnb : (𝓝[Ico 0 t₀] t₀).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ (hm_gt_before t ht).le)
  have hm_ge_on_t₀ : ∀ t ∈ Icc 0 t₀, ∀ q ∈ K_off, ε₀ / 2 ≤ dSq t q := by
    intro t ht q hq
    by_cases heq : t = t₀
    · subst heq; linarith [hm_le_dSq t₀ q hq]
    · exact (hm_gt_before t ⟨ht.1, lt_of_le_of_ne ht.2 heq⟩).le.trans (hm_le_dSq t q hq)
  -- Step 3: Pick `q₀ ∈ K_off` with `dSq t₀ q₀ < (3 / 4) * ε₀` and small `ε > 0`.
  have hlt_sqrt : d_inf t₀ < Real.sqrt ((3 / 4 : ℝ) * ε₀) := by
    have h1 : (d_inf t₀) ^ 2 < (3 / 4 : ℝ) * ε₀ := by change m t₀ < _; linarith
    have := Real.sqrt_lt_sqrt (sq_nonneg (d_inf t₀)) h1
    rwa [Real.sqrt_sq (hdinf_nn t₀)] at this
  obtain ⟨_, ⟨q₀, hq₀_K, rfl⟩, hq₀_lt⟩ := exists_lt_of_csInf_lt (hKoff_ne.image (d_fn t₀)) hlt_sqrt
  have hq₀_dSq_lt : dSq t₀ q₀ < (3 / 4 : ℝ) * ε₀ := by
    have := pow_lt_pow_left₀ hq₀_lt (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at this
  let den_q₀ : ℝ := Real.log (1 + ‖F (t₀, q₀.1)‖ ^ 2) + Real.log (1 + ‖F (t₀, q₀.2)‖ ^ 2) + 12 * t₀ + 1
  have hden_pos : 0 < den_q₀ := by
    have h1 : 0 ≤ Real.log (1 + ‖F (t₀, q₀.1)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (t₀, q₀.1)‖])
    have h2 : 0 ≤ Real.log (1 + ‖F (t₀, q₀.2)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (t₀, q₀.2)‖])
    dsimp [den_q₀]; linarith
  let ε : ℝ := min (min (ε₀ / 32) (Real.sqrt (ε₀ / 2))) ((ε₀ / 8) / den_q₀) / 2
  have hε_pos : 0 < ε := half_pos (lt_min (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))) (div_pos (by positivity) hden_pos))
  have hε_32 : ε ≤ ε₀ / 32 := by
    have h1 : ε ≤ (ε₀ / 32) / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hε_sqrt : ε ≤ Real.sqrt (ε₀ / 2) := by
    have h1 : ε ≤ Real.sqrt (ε₀ / 2) / 2 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have h2 : 0 < Real.sqrt (ε₀ / 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hε_den : ε * den_q₀ < ε₀ / 8 := by
    have h1 : ε ≤ ((ε₀ / 8) / den_q₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have h2 : 0 < (ε₀ / 8) / den_q₀ := div_pos (by positivity) hden_pos
    exact (lt_div_iff₀ hden_pos).mp (by linarith)
  -- Step 4: Coercive logarithmic barrier `Φ_ε` and first hitting time `t* ∈ (0, t₀]`.
  let Φ_ε : ℝ × (M × M) → ℝ := fun p ↦
    dSq p.1 p.2 + ε * (Real.log (1 + ‖F (p.1, p.2.1)‖ ^ 2) + Real.log (1 + ‖F (p.1, p.2.2)‖ ^ 2)) + 12 * ε * p.1
  have hΦ_cont : ContinuousOn Φ_ε (Icc 0 T₁ ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × (M × M) ↦ F (p.1, p.2.1)) (Icc 0 T₁ ×ˢ univ) :=
      hFcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have h2 : ContinuousOn (fun p : ℝ × (M × M) ↦ F (p.1, p.2.2)) (Icc 0 T₁ ×ˢ univ) :=
      hFcont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hl1 : ContinuousOn (fun p : ℝ × (M × M) ↦ Real.log (1 + ‖F (p.1, p.2.1)‖ ^ 2)) (Icc 0 T₁ ×ˢ univ) :=
      (continuousOn_const.add (h1.norm.pow 2)).log fun p _ ↦ by
        change 1 + ‖F (p.1, p.2.1)‖ ^ 2 ≠ 0
        positivity
    have hl2 : ContinuousOn (fun p : ℝ × (M × M) ↦ Real.log (1 + ‖F (p.1, p.2.2)‖ ^ 2)) (Icc 0 T₁ ×ˢ univ) :=
      (continuousOn_const.add (h2.norm.pow 2)).log fun p _ ↦ by
        change 1 + ‖F (p.1, p.2.2)‖ ^ 2 ≠ 0
        positivity
    exact (((h1.sub h2).norm.pow 2).add (continuousOn_const.mul (hl1.add hl2))).add
      (continuousOn_const.mul continuousOn_fst)
  let R_ε : ℝ := max (Real.sqrt (Real.exp (2 * ε₀ / ε))) (max ‖F (t₀, q₀.1)‖ ‖F (t₀, q₀.2)‖)
  let B_ε : Set M := Prod.snd '' ((fun p : Icc 0 T₁ × M ↦ F (p.1.1, p.2)) ⁻¹' Metric.closedBall 0 R_ε)
  have hBε_comp : IsCompact B_ε :=
    (hProp_prod.isCompact_preimage (isCompact_closedBall 0 R_ε)).image continuous_snd
  let S_ε : Set (M × M) := (B_ε ×ˢ B_ε) ∩ K_off
  have hSε_comp : IsCompact S_ε := (hBε_comp.prod hBε_comp).inter_right hKoff_closed
  have hmem_Sε_of_le : ∀ t ∈ Icc 0 t₀, ∀ q ∈ K_off, Φ_ε (t, q) ≤ ε₀ → q ∈ S_ε := by
    intro t ht q hq hle
    have hlog1_nn : 0 ≤ Real.log (1 + ‖F (t, q.1)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (t, q.1)‖])
    have hlog2_nn : 0 ≤ Real.log (1 + ‖F (t, q.2)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (t, q.2)‖])
    have ht_Icc : t ∈ Icc 0 T₁ := ⟨ht.1, ht.2.trans ht₀_A.1.2⟩
    have hbd1 : ‖F (t, q.1)‖ ≤ R_ε := by
      have hlog_le : Real.log (1 + ‖F (t, q.1)‖ ^ 2) ≤ 2 * ε₀ / ε := by
        rw [le_div_iff₀ hε_pos]; dsimp [Φ_ε] at hle
        nlinarith [sq_nonneg ‖F (t, q.1) - F (t, q.2)‖, mul_nonneg hε_pos.le ht.1]
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity)] at hexp
      have hsq : ‖F (t, q.1)‖ ^ 2 ≤ Real.exp (2 * ε₀ / ε) := by linarith
      calc ‖F (t, q.1)‖ = Real.sqrt (‖F (t, q.1)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (Real.exp (2 * ε₀ / ε)) := Real.sqrt_le_sqrt hsq
        _ ≤ R_ε := le_max_left _ _
    have hbd2 : ‖F (t, q.2)‖ ≤ R_ε := by
      have hlog_le : Real.log (1 + ‖F (t, q.2)‖ ^ 2) ≤ 2 * ε₀ / ε := by
        rw [le_div_iff₀ hε_pos]; dsimp [Φ_ε] at hle
        nlinarith [sq_nonneg ‖F (t, q.1) - F (t, q.2)‖, mul_nonneg hε_pos.le ht.1]
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity)] at hexp
      have hsq : ‖F (t, q.2)‖ ^ 2 ≤ Real.exp (2 * ε₀ / ε) := by linarith
      calc ‖F (t, q.2)‖ = Real.sqrt (‖F (t, q.2)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (Real.exp (2 * ε₀ / ε)) := Real.sqrt_le_sqrt hsq
        _ ≤ R_ε := le_max_left _ _
    exact ⟨⟨⟨(⟨t, ht_Icc⟩, q.1), by rwa [mem_preimage, Metric.mem_closedBall, dist_zero_right], rfl⟩,
      ⟨(⟨t, ht_Icc⟩, q.2), by rwa [mem_preimage, Metric.mem_closedBall, dist_zero_right], rfl⟩⟩, hq⟩
  have hΦ_t₀_lt : Φ_ε (t₀, q₀) < ε₀ := by
    dsimp [Φ_ε, den_q₀] at hε_den ⊢
    linarith
  have hq₀_Sε : q₀ ∈ S_ε := hmem_Sε_of_le t₀ ⟨ht₀_pos.le, le_rfl⟩ q₀ hq₀_K hΦ_t₀_lt.le
  let A_ε : Set ℝ := Prod.fst '' ((Icc 0 t₀ ×ˢ S_ε) ∩ Φ_ε ⁻¹' Iic ε₀)
  have hΦ_sub_cont : ContinuousOn Φ_ε (Icc 0 t₀ ×ˢ S_ε) :=
    hΦ_cont.mono (prod_mono (Icc_subset_Icc le_rfl ht₀_A.1.2) (subset_univ _))
  have hAε_comp : IsCompact A_ε :=
    ((isCompact_Icc.prod hSε_comp).of_isClosed_subset
      (hΦ_sub_cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod hSε_comp.isClosed) isClosed_Iic)
      inter_subset_left).image continuous_fst
  have hAε_ne : A_ε.Nonempty :=
    ⟨t₀, (t₀, q₀), ⟨⟨⟨ht₀_pos.le, le_rfl⟩, hq₀_Sε⟩, hΦ_t₀_lt.le⟩, rfl⟩
  let tstar : ℝ := sInf A_ε
  have htstar_A : tstar ∈ A_ε := hAε_comp.isClosed.csInf_mem hAε_ne hAε_comp.bddBelow
  obtain ⟨⟨_, ⟨pstar, qstar⟩⟩, ⟨⟨htstar_Icc, hpq_Sε⟩, hΦ_le⟩, htstar_eq⟩ := htstar_A
  dsimp only at htstar_eq
  subst htstar_eq
  have hgt_before : ∀ t ∈ Ico 0 tstar, ∀ r ∈ K_off, ε₀ < Φ_ε (t, r) := by
    intro t ht r hr
    by_contra! hle
    have ht_Icc : t ∈ Icc 0 t₀ := ⟨ht.1, ht.2.le.trans htstar_Icc.2⟩
    have hr_S : r ∈ S_ε := hmem_Sε_of_le t ht_Icc r hr hle
    have htA : t ∈ A_ε := ⟨(t, r), ⟨⟨ht_Icc, hr_S⟩, hle⟩, rfl⟩
    have := csInf_le hAε_comp.bddBelow htA
    linarith [ht.2]
  have htstar_pos : 0 < tstar := by
    refine lt_of_le_of_ne htstar_Icc.1 fun h0 ↦ ?_
    have h1 : Φ_ε (0, (pstar, qstar)) ≤ ε₀ := by simpa [← h0] using hΦ_le
    have h2 : δ₀ ^ 2 ≤ dSq 0 (pstar, qstar) := hδ₀ (pstar, qstar) hpq_Sε.2
    have hl1 : 0 ≤ Real.log (1 + ‖F (0, pstar)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (0, pstar)‖])
    have hl2 : 0 ≤ Real.log (1 + ‖F (0, qstar)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (0, qstar)‖])
    dsimp [Φ_ε] at h1; nlinarith
  have htstar_Icc_T₁ : tstar ∈ Icc 0 T₁ := ⟨htstar_Icc.1, htstar_Icc.2.trans ht₀_A.1.2⟩
  have htstar_oo : tstar ∈ Ioo 0 T := ⟨htstar_pos, lt_of_le_of_lt htstar_Icc_T₁.2 hT₁.2⟩
  have hΦ_eq : Φ_ε (tstar, (pstar, qstar)) = ε₀ := by
    refine le_antisymm hΦ_le ?_
    have hc : ContinuousOn (fun t ↦ Φ_ε (t, (pstar, qstar))) (Icc 0 T₁) :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, mem_univ _⟩
    have hlim : Tendsto (fun t ↦ Φ_ε (t, (pstar, qstar))) (𝓝[Ico 0 tstar] tstar)
        (𝓝 (Φ_ε (tstar, (pstar, qstar)))) :=
      (hc tstar htstar_Icc_T₁).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans htstar_Icc_T₁.2⟩
    have hnb : (𝓝[Ico 0 tstar] tstar).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico htstar_pos.ne]; exact ⟨htstar_pos.le, le_rfl⟩)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ (hgt_before t ht (pstar, qstar) hpq_Sε.2).le)
  have hmin_tstar : ∀ r ∈ K_off, Φ_ε (tstar, (pstar, qstar)) ≤ Φ_ε (tstar, r) := by
    intro r hr
    by_contra! hlt
    have hc : ContinuousOn (fun t ↦ Φ_ε (t, r)) (Icc 0 T₁) :=
      hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, mem_univ _⟩
    have hlim : Tendsto (fun t ↦ Φ_ε (t, r)) (𝓝[Ico 0 tstar] tstar) (𝓝 (Φ_ε (tstar, r))) :=
      (hc tstar htstar_Icc_T₁).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans htstar_Icc_T₁.2⟩
    have hnb : (𝓝[Ico 0 tstar] tstar).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico htstar_pos.ne]; exact ⟨htstar_pos.le, le_rfl⟩)
    obtain ⟨t, ht_lt, ht_mem⟩ := ((hlim.eventually (gt_mem_nhds (hlt.trans_eq hΦ_eq))).and self_mem_nhdsWithin).exists
    linarith [hgt_before t ht_mem r hr]
  have hpq_int : (pstar, qstar) ∈ interior K_off := by
    by_contra hnot
    have hfr : (pstar, qstar) ∈ frontier K_off := ⟨subset_closure hpq_Sε.2, hnot⟩
    have hl1 : 0 ≤ Real.log (1 + ‖F (tstar, pstar)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (tstar, pstar)‖])
    have hl2 : 0 ≤ Real.log (1 + ‖F (tstar, qstar)‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖F (tstar, qstar)‖])
    dsimp [Φ_ε] at hΦ_eq
    nlinarith [hδc tstar htstar_Icc_T₁ (pstar, qstar) hfr, mul_pos hε_pos htstar_pos]
  have hw_sq : ε₀ / 2 ≤ ‖F (tstar, pstar) - F (tstar, qstar)‖ ^ 2 :=
    hm_ge_on_t₀ tstar htstar_Icc (pstar, qstar) hpq_Sε.2
  -- Step 5: Spatial second variation vs. time derivative at `(t*, p*, q*)`.
  have hslice_smooth : ContMDiff IP 𝓘(ℝ, E) ∞ (fun w : M ↦ F (tstar, w)) :=
    contMDiffOn_univ.mp (hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ ↦ ⟨⟨htstar_oo.1.le, htstar_oo.2⟩, mem_univ _⟩))
  have hspatial := inner_meanCurvature_barrier_ineq hdim hslice_smooth
    (hImm tstar ⟨htstar_oo.1.le, htstar_oo.2⟩) hpq_int hε_pos hε₀_pos hε_32 hε_sqrt hw_sq
    (fun r hr ↦ by
      have h := hmin_tstar r hr
      dsimp [Φ_ε, dSq] at h
      linarith)
  have hderiv_p := hFlow tstar htstar_oo pstar
  have hderiv_q := hFlow tstar htstar_oo qstar
  have hφ_deriv : HasDerivAt (fun t ↦ Φ_ε (t, (pstar, qstar)))
      (2 * ⟪F (tstar, pstar) - F (tstar, qstar) + (ε * (1 + ‖F (tstar, pstar)‖ ^ 2)⁻¹) • F (tstar, pstar),
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) pstar⟫_ℝ -
       2 * ⟪F (tstar, pstar) - F (tstar, qstar) - (ε * (1 + ‖F (tstar, qstar)‖ ^ 2)⁻¹) • F (tstar, qstar),
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) qstar⟫_ℝ + 12 * ε) tstar := by
    have hraw := ((hderiv_p.sub hderiv_q).norm_sq.add
      (((hasDerivAt_log_one_add_norm_sq hderiv_p).add (hasDerivAt_log_one_add_norm_sq hderiv_q)).const_mul ε)).add
      (by simpa using (hasDerivAt_id tstar).const_mul (12 * ε))
    have hval : 2 * ⟪F (tstar, pstar) - F (tstar, qstar),
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) pstar -
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) qstar⟫_ℝ +
        ε * (2 * (1 + ‖F (tstar, pstar)‖ ^ 2)⁻¹ * ⟪F (tstar, pstar),
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) pstar⟫_ℝ +
          2 * (1 + ‖F (tstar, qstar)‖ ^ 2)⁻¹ * ⟪F (tstar, qstar),
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) qstar⟫_ℝ) + 12 * ε =
        2 * ⟪F (tstar, pstar) - F (tstar, qstar) + (ε * (1 + ‖F (tstar, pstar)‖ ^ 2)⁻¹) • F (tstar, pstar),
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) pstar⟫_ℝ -
        2 * ⟪F (tstar, pstar) - F (tstar, qstar) - (ε * (1 + ‖F (tstar, qstar)‖ ^ 2)⁻¹) • F (tstar, qstar),
          materialImmersionMeanCurvature (fun w ↦ F (tstar, w)) qstar⟫_ℝ + 12 * ε := by
      simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left,
        RCLike.conj_to_real]
      ring
    exact hval ▸ hraw
  have hφ_le_0 := deriv_nonpos_of_gt_on_Ico htstar_pos hφ_deriv hΦ_eq
    (fun t ht ↦ hgt_before t ht (pstar, qstar) hpq_Sε.2)
  linarith

end MainTheorems

end LeanGeometry.Ilmanen1995
