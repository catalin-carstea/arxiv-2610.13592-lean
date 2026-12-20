module

public import MathlibOnly.Statements
public import Proof.Assembly
import all TauCeti.Geometry.Manifold.Boundary.Charts
import all TauCeti.Geometry.Manifold.Boundary.Model
import all TauCeti.Topology.OpenPartialHomeomorph.Constructions
import all TauCeti.Geometry.Manifold.Riemannian.Laplacian
import all TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import all TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import all TauCeti.Geometry.Manifold.Boundary.Orientation
import all TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

@[expose] public section
noncomputable section

open Bundle Set
open scoped Manifold ContDiff ConformalPoisson.MathlibOnly

namespace ConformalPoisson.MathlibOnly

variable {n : ℕ} {M M₁ M₂ : Type*}
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ω M]
  [IsManifold (𝓡∂ (n + 1)) ω M₁]
  [IsManifold (𝓡∂ (n + 1)) ω M₂]


/-- Both atlases restrict each preferred ambient chart to the zeroth coordinate hyperplane. -/
theorem boundaryChartedSpace_eq :
    (boundaryChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M)) =
      TauCeti.boundaryChartedSpace := by
  with_unfolding_all rfl

/-- The explicit trace of the Riesz-gradient covariant derivative is the released operator. -/
theorem schrodinger_eq (g : Metric (n := n) (M := M)) (q u : M → ℝ) (x : M) :
    schrodinger g q u x = ConformalPoisson.schrodinger g q u x := by
  with_unfolding_all rfl

theorem isDirichletSolution_iff (g : Metric (n := n) (M := M)) (q u : M → ℝ)
    (f : ((𝓡∂ (n + 1)).boundary M) → ℝ) :
    IsDirichletSolution g q f u ↔ ConformalPoisson.IsDirichletSolution g q f u := by
  simp only [IsDirichletSolution, ConformalPoisson.IsDirichletSolution, schrodinger_eq]

theorem isOutwardUnitNormal_iff (g : Metric (n := n) (M := M))
    (x : (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) (x : M)) :
    IsOutwardUnitNormal g x v ↔ ConformalPoisson.IsOutwardUnitNormal g x v := by
  have hx : (x : M) ∈ (𝓡∂ (n + 1)).boundary M := x.property
  unfold IsOutwardUnitNormal ConformalPoisson.IsOutwardUnitNormal TauCeti.IsOutwardPointing
  rw [and_iff_right hx]
  with_unfolding_all rfl

/-- Translate the analytic coefficients with their original nonresonance proof. -/
def AnalyticProblem.toReleased (A : AnalyticProblem (n := n) (M := M)) :
    ConformalPoisson.AnalyticProblem (n := n) (M := M) where
  metric := A.metric
  potential := A.potential
  analytic_potential := A.analytic_potential
  nonresonant u hu := by
    with_unfolding_all exact A.nonresonant u ((isDirichletSolution_iff _ _ _ _).mpr hu)

/-- The solver carries exactly the same function on each boundary datum. -/
def DirichletSolver.toReleased {g : Metric (n := n) (M := M)} {q : M → ℝ}
    (S : DirichletSolver g q) : ConformalPoisson.DirichletSolver g q where
  solve := S.solve
  correct f hf := by
    with_unfolding_all exact (isDirichletSolution_iff _ _ _ _).mp (S.correct f hf)

variable {A₁ : AnalyticProblem (n := n) (M := M₁)} {A₂ : AnalyticProblem (n := n) (M := M₂)}
  {V₁ : TopologicalSpace.Opens M₁} {V₂ : TopologicalSpace.Opens M₂}

/-- Transport the boundary identification, solvers, normals and local measurements together. -/
def MatchingMeasurements.toReleased (D : MatchingMeasurements A₁ A₂ V₁ V₂) :
    ConformalPoisson.MatchingMeasurements A₁.toReleased A₂.toReleased V₁ V₂ where
  boundaryIdentification := by
    exact cast (by with_unfolding_all rfl) D.boundaryIdentification
  patches_match := by
    with_unfolding_all exact D.patches_match
  patch_nonempty := D.patch_nonempty
  solver₁ := by
    exact cast (by with_unfolding_all rfl) D.solver₁.toReleased
  solver₂ := by
    exact cast (by with_unfolding_all rfl) D.solver₂.toReleased
  normal₁ := D.normal₁
  normal₂ := D.normal₂
  normal₁_spec x := by
    with_unfolding_all exact (isOutwardUnitNormal_iff _ _ _).mp (D.normal₁_spec x)
  normal₂_spec x := by
    with_unfolding_all exact (isOutwardUnitNormal_iff _ _ _).mp (D.normal₂_spec x)
  local_DN_equal f x hx := by
    with_unfolding_all exact D.local_DN_equal ⟨f.val, f.property⟩ x hx

/-- The witness correspondence leaves the diffeomorphism and multiplier unchanged. -/
def gaugePairEquiv (V₁ : TopologicalSpace.Opens M₁) (V₂ : TopologicalSpace.Opens M₂) :
    GaugePair (n := n) V₁ V₂ ≃ ConformalPoisson.GaugePair (n := n) V₁ V₂ where
  toFun P := ⟨P.map, P.multiplier, P.analytic, P.positive⟩
  invFun P := ⟨P.map, P.multiplier, P.analytic, P.positive⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem realizesTheorem_iff (D : MatchingMeasurements A₁ A₂ V₁ V₂)
    (P : GaugePair (n := n) V₁ V₂) :
    P.RealizesTheorem V₁ V₂ D.boundaryIdentification A₁.smoothMetric A₂.smoothMetric
        A₁.potential A₂.potential D.solver₁ D.solver₂ D.normal₁ ↔
      (gaugePairEquiv V₁ V₂ P).RealizesTheorem V₁ V₂ D.toReleased.boundaryIdentification
        A₁.toReleased.smoothMetric A₂.toReleased.smoothMetric A₁.potential A₂.potential
        D.toReleased.solver₁ D.toReleased.solver₂ D.toReleased.normal₁ := by
  unfold GaugePair.RealizesTheorem ConformalPoisson.GaugePair.RealizesTheorem
  simp only [schrodinger_eq]
  with_unfolding_all rfl

/-- Existence and uniqueness of the same geometric pair are equivalent on the two interfaces. -/
theorem theoremOneOneResult_iff (D : MatchingMeasurements A₁ A₂ V₁ V₂) :
    TheoremOneOneResult A₁ A₂ V₁ V₂ D ↔
      ConformalPoisson.TheoremOneOneResult A₁.toReleased A₂.toReleased V₁ V₂ D.toReleased := by
  let e := gaugePairEquiv (n := n) V₁ V₂
  constructor
  · rintro ⟨P, hP, hu⟩
    refine ⟨e P, (realizesTheorem_iff D P).mp hP, ?_⟩
    intro Q hQ
    have hr : e (e.symm Q) = Q := e.apply_symm_apply Q
    have hp := (realizesTheorem_iff D (e.symm Q)).mpr (hr.symm ▸ hQ)
    exact hr.symm.trans (congrArg e (hu _ hp))
  · rintro ⟨Q, hQ, hu⟩
    have hr : e (e.symm Q) = Q := e.apply_symm_apply Q
    refine ⟨e.symm Q, (realizesTheorem_iff D (e.symm Q)).mpr (hr.symm ▸ hQ), ?_⟩
    intro P hP
    exact e.injective ((hu _ ((realizesTheorem_iff D P).mp hP)).trans hr.symm)

end ConformalPoisson.MathlibOnly
