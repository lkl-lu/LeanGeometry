module

public import LeanGeometry.Ilmanen1995.UnrestrictedIntegralCurvature

/-! # Space-time integral curvature estimate for mean curvature flow of surfaces

Ilmanen (1995), Theorem 4, equation (11), on slicewise proper smooth mean
curvature flows of 2-manifolds without any finiteness restriction on global
genus:

- `unrestricted_integral_curvature_of_slicewise_proper_flow`,
  `unrestricted_cylinder_integral_curvature_of_slicewise_proper_flow`, and
  `unrestricted_integral_curvature_of_global_area_ratio` state the strong
  (`ε = 0`) `ℝ≥0∞` inequality and all-`ε > 0` `EReal` inequalities for any
  slicewise proper flow (including infinite global genus, in which case the
  right-hand side evaluates to `⊤`).
- `local_integral_curvature_of_slicewise_proper_flow` proves `IntervalIntegrable`
  and the finite real Bochner integral estimate on `B_r(y) × [t - r², t)`
  assuming a uniform finite doubled-ball genus bound
  `materialTwiceCappedGenus ∞ ((fun x ↦ F (s, x)) ⁻¹' Metric.ball y (2 * r)) ≤ G`
  for all `s ∈ [t - r², t)`, even when the global genus of `M` is infinite.
-/
