module

public import MathlibOnly.Statements
import MathlibOnly.Equivalence
import Solution

public section
open Set
open scoped Manifold ContDiff

namespace ConformalPoisson.MathlibOnly

variable {n : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [T2Space M₁] [T2Space M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ω M₁] [IsManifold (𝓡∂ (n + 1)) ω M₂]
  [CompactSpace M₁] [CompactSpace M₂]
  [MeasurableSpace M₁] [BorelSpace M₁] [MeasurableSpace M₂] [BorelSpace M₂]
  [MeasurableSpace ((𝓡∂ (n + 1)).boundary M₁)] [BorelSpace ((𝓡∂ (n + 1)).boundary M₁)]
  [MeasurableSpace ((𝓡∂ (n + 1)).boundary M₂)] [BorelSpace ((𝓡∂ (n + 1)).boundary M₂)]

/-- The released Conformal Poisson theorem stated in the Mathlib-only interface. -/
theorem theorem_1_1 (hn : 2 ≤ n)
    (hconnected₁ : IsConnected (univ : Set M₁)) (hconnected₂ : IsConnected (univ : Set M₂))
    (A₁ : AnalyticProblem (n := n) (M := M₁)) (A₂ : AnalyticProblem (n := n) (M := M₂))
    (V₁ : TopologicalSpace.Opens M₁) (V₂ : TopologicalSpace.Opens M₂)
    (D : MatchingMeasurements A₁ A₂ V₁ V₂) :
    Theorem11 hn hconnected₁ hconnected₂ A₁ A₂ V₁ V₂ D :=
  (theoremOneOneResult_iff D).mpr
    (ConformalPoisson.theorem_1_1 hn hconnected₁ hconnected₂ A₁.toReleased A₂.toReleased V₁ V₂
      D.toReleased)

end ConformalPoisson.MathlibOnly
