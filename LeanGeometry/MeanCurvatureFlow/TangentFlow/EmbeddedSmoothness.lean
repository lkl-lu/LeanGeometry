module

public import LeanGeometry.Ilmanen1995.Theorem2EmbeddedSmoothness

/-! # Global smoothness of embedded tangent flows in three-dimensional space

Ilmanen (1995), Theorem 2 (pp. 4 and 27–28): in ambient dimension 3, every
tangent flow of an embedded smooth mean curvature flow of a boundaryless
2-manifold with finite twice-capped genus (`materialTwiceCappedGenus ∞ univ ≤ G`)
and initial quadratic area-ratio growth (`≤ D * π * q ^ 2`) is everywhere a
smooth (`C^∞`) embedded self-shrinker at every negative time `s < 0`, with no
branch points or isolated singularities.

Public entry points in `LeanGeometry.Ilmanen1995` cover:
- slicewise-proper, slicewise-embedded flows
  (`theorem2_slicewise_proper_embedded_tangent_flow_smooth`),
- compact initially embedded flows
  (`theorem2_compact_embedded_tangent_flow_smooth`),
- noncompact initially embedded flows with pre-singular control on compact time
  intervals (`theorem2_noncompact_embedded_tangent_flow_smooth` and
  `theorem2_noncompact_embedded_tangent_flow_smooth_of_separation_at_infinity`),
- and prescribed weak-limit (`IsWeakAreaBlowupAt`) companions for all three
  regimes preserving the caller's given weak limit `ν`.

The smoothness predicate `IsSmoothEmbeddedShrinkerAt` asserts local `C^∞`
embeddedness of the support `(ν s).support` with self-similar negative-time
scaling; no claim of multiplicity one or smooth convergence of the rescaled
flows is made.
-/
