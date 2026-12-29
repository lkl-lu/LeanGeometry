module

public import LeanGeometry.Ilmanen1995.SmoothMaterialLocalCurvatureEstimate
public import LeanGeometry.Ilmanen1995.AnnularLocalCurvatureEstimate

/-! # Local curvature estimate for immersed surfaces

For a proper immersion into an open ball and `0 < ε ≤ 1`,
`LeanGeometry.Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion_Icc`
proves Ilmanen's Theorem 3 (eq. (10)) using only the printed area-ratio
interval `[1, R]`. The earlier `(0, R]` interface
`correctedLocalCurvatureEstimate_of_smoothImmersion` is preserved unchanged and
recovered via `correctedLocalCurvatureEstimate_of_smoothImmersion_via_Icc`.
No flow is needed.
-/
