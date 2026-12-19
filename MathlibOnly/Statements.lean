module

public import MathlibOnly.Boundary
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section
open Bundle Set
open scoped Manifold ContDiff ConformalPoisson.MathlibOnly
noncomputable section

instance {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ω M] :
    IsManifold (𝓡∂ (n + 1)) 1 M := .of_le (n := ω) (by decide)

noncomputable section RefPart_NativeDefinitions

/-!
Concrete geometric interfaces being tested before preparation of the reference.
The Laplacian has the sign used in the selected paper.
-/


open Bundle Set
open scoped Manifold ContDiff

namespace ConformalPoisson.MathlibOnly

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ω M]

abbrev Metric (k : ℕ∞ω := ∞) :=
  ContMDiffRiemannianMetric (𝓡∂ (n + 1)) k
    (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M => TangentSpace (𝓡∂ (n + 1)) x)

/-- The real vector space of smooth boundary functions with compact support in Γ. -/
def boundaryDatumSubmodule (Γ : Set ((𝓡∂ (n + 1)).boundary M)) :
    Submodule ℝ (((𝓡∂ (n + 1)).boundary M) → ℝ) where
  carrier := {f | ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Γ}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' hf hg :=
    ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' a f hf :=
    ⟨contMDiff_const.smul (I := 𝓘(ℝ)) hf.1, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => a) f).trans hf.2.2⟩

abbrev BoundaryDatum (Γ : Set ((𝓡∂ (n + 1)).boundary M)) :=
  boundaryDatumSubmodule Γ

/-- The Riemannian gradient is the fibrewise Riesz representative of the differential. -/
def gradient (g : Metric (n := n) (M := M)) (u : M → ℝ) (x : M) :
    TangentSpace (𝓡∂ (n + 1)) x := by
  letI : RiemannianBundle (fun y : M => TangentSpace (𝓡∂ (n + 1)) y) := ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) x
  letI : CompleteSpace (TangentSpace (𝓡∂ (n + 1)) x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡∂ (n + 1)) x)
  exact (InnerProductSpace.toDual ℝ (TangentSpace (𝓡∂ (n + 1)) x)).symm
    (mvfderiv (𝓡∂ (n + 1)) u x)

/-- The Laplacian is the trace of the covariant derivative of the gradient.
The sign of the Schrödinger operator is `-Δ + q`. -/
def schrodinger (g : Metric (n := n) (M := M)) (q u : M → ℝ) (x : M) : ℝ :=
  letI : RiemannianBundle (fun y : M => TangentSpace (𝓡∂ (n + 1)) y) := ⟨g.toRiemannianMetric⟩
  letI : IsManifold (𝓡∂ (n + 1)) 2 M := IsManifold.of_le (n := ω) (by decide)
  letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1
      (EuclideanSpace ℝ (Fin (n + 1))) (fun y : M => TangentSpace (𝓡∂ (n + 1)) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by decide)
  (-LinearMap.trace ℝ (TangentSpace (𝓡∂ (n + 1)) x)
      (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M (gradient g u) x).toLinearMap +
    q x * u x)

/-- A smooth solution on the whole manifold with the stated full boundary trace. -/
def IsDirichletSolution (g : Metric (n := n) (M := M)) (q : M → ℝ)
    (f : ((𝓡∂ (n + 1)).boundary M) → ℝ) (u : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ u ∧
    (∀ x ∈ (𝓡∂ (n + 1)).interior M, schrodinger g q u x = 0) ∧
    (∀ x : (𝓡∂ (n + 1)).boundary M, u x = f x)

/-- The smooth zero-boundary kernel is trivial; elliptic Fredholm theory supplies the inverse. -/
def Nonresonant (g : Metric (n := n) (M := M)) (q : M → ℝ) : Prop :=
  ∀ u : M → ℝ, IsDirichletSolution g q 0 u → u = 0

/-- Outward direction, unit length and orthogonality to the intrinsic boundary tangent. -/
def IsOutwardUnitNormal (g : Metric (n := n) (M := M))
    (x : (𝓡∂ (n + 1)).boundary M) (v : TangentSpace (𝓡∂ (n + 1)) (x : M)) :
    Prop :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡∂ (n + 1)) (x : M) x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (extChartAt (𝓡∂ (n + 1)) (x : M)) x v)) 0 < 0 ∧
    g.inner x v v = 1 ∧
    ∀ w : TangentSpace (𝓡 n) x,
      g.inner x v (mfderiv (𝓡 n) (𝓡∂ (n + 1))
        (fun y : (𝓡∂ (n + 1)).boundary M => (y : M)) x w) = 0

/-- Normal differentiation acts on the same solution used for the Dirichlet problem. -/
def normalDerivative (ν : (x : (𝓡∂ (n + 1)).boundary M) →
    TangentSpace (𝓡∂ (n + 1)) (x : M)) (u : M → ℝ)
    (x : (𝓡∂ (n + 1)).boundary M) : ℝ :=
  mvfderiv (𝓡∂ (n + 1)) u x (ν x)

end ConformalPoisson.MathlibOnly

end RefPart_NativeDefinitions

noncomputable section RefPart_ObservedDomain

/-! Native observed domains for the boundary geometry of Theorem 1.1. -/

open Set

namespace ConformalPoisson.MathlibOnly

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I 1 M]

/-- An ambient open set represents an arbitrary relatively open boundary patch. -/
noncomputable def observedDomain (V : TopologicalSpace.Opens M) : TopologicalSpace.Opens M :=
  ⟨I.interior M ∪ V, (I.isOpen_interior one_ne_zero).union V.isOpen⟩

theorem observedDomain_eq_interior_union_patch (V : TopologicalSpace.Opens M) :
    (observedDomain I V : Set M) = I.interior M ∪ (I.boundary M ∩ V) := by
  change I.interior M ∪ V = I.interior M ∪ (I.boundary M ∩ V)
  rw [Set.union_inter_distrib_left, I.interior_union_boundary_eq_univ, Set.univ_inter]

theorem boundary_inter_observedDomain (V : TopologicalSpace.Opens M) :
    I.boundary M ∩ (observedDomain I V : Set M) = I.boundary M ∩ V := by
  change I.boundary M ∩ (I.interior M ∪ V) = _
  rw [Set.inter_union_distrib_left,
    (I.disjoint_interior_boundary.symm).inter_eq, Set.empty_union]

end ConformalPoisson.MathlibOnly

end RefPart_ObservedDomain

noncomputable section RefPart_Conclusion

/-! The full geometric conclusion of the selected Theorem 1.1, before its proof assignment. -/


open Bundle Set
open scoped Manifold ContDiff

namespace ConformalPoisson.MathlibOnly

variable {n : ℕ} {M M₁ M₂ : Type*}
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ω M]
  [IsManifold (𝓡∂ (n + 1)) ω M₁]
  [IsManifold (𝓡∂ (n + 1)) ω M₂]

def observedPatch (V : TopologicalSpace.Opens M) :
    Set ((𝓡∂ (n + 1)).boundary M) :=
  {x | (x : M) ∈ V}

/-- Extension by zero is used only through its germ at points of the open domain. -/
def extendFromOpen (U : TopologicalSpace.Opens M) (c : U → ℝ) : M → ℝ := by
  classical
  exact fun x => if hx : x ∈ U then c ⟨x, hx⟩ else 0

@[simp]
theorem extendFromOpen_apply (U : TopologicalSpace.Opens M) (c : U → ℝ) (x : U) :
    extendFromOpen U c x = c x := by
  classical
  simp [extendFromOpen, x.property]

/-- A specified solver must solve the concrete operator for every smooth full boundary datum. -/
structure DirichletSolver (g : Metric (n := n) (M := M)) (q : M → ℝ) where
  solve : (((𝓡∂ (n + 1)).boundary M) → ℝ) → M → ℝ
  correct : ∀ f, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f →
    IsDirichletSolution g q f (solve f)

/-- A common analytic map and multiplier on the interior together with the observed patch. -/
structure GaugePair (V₁ : TopologicalSpace.Opens M₁) (V₂ : TopologicalSpace.Opens M₂) where
  map : Diffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
    (observedDomain (𝓡∂ (n + 1)) V₁) (observedDomain (𝓡∂ (n + 1)) V₂) ω
  multiplier : (observedDomain (𝓡∂ (n + 1)) V₁) → ℝ
  analytic : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ω multiplier
  positive : ∀ x, 0 < multiplier x

variable (V₁ : TopologicalSpace.Opens M₁) (V₂ : TopologicalSpace.Opens M₂)

/-- The local measurements use the fixed analytic identification of the entire boundaries. -/
def LocalDNMapsEqual
    (β : Diffeomorph (𝓡 n) (𝓡 n)
      ((𝓡∂ (n + 1)).boundary M₁) ((𝓡∂ (n + 1)).boundary M₂) ω)
    (g₁ : Metric (n := n) (M := M₁)) (g₂ : Metric (n := n) (M := M₂))
    (q₁ : M₁ → ℝ) (q₂ : M₂ → ℝ)
    (S₁ : DirichletSolver g₁ q₁) (S₂ : DirichletSolver g₂ q₂)
    (ν₁ : (x : (𝓡∂ (n + 1)).boundary M₁) →
      TangentSpace (𝓡∂ (n + 1)) (x : M₁))
    (ν₂ : (x : (𝓡∂ (n + 1)).boundary M₂) →
      TangentSpace (𝓡∂ (n + 1)) (x : M₂)) : Prop :=
  ∀ f : BoundaryDatum (observedPatch (n := n) V₁),
    ∀ x : (𝓡∂ (n + 1)).boundary M₁, (x : M₁) ∈ V₁ →
      normalDerivative ν₁ (S₁.solve f.val) x =
        normalDerivative ν₂ (S₂.solve (f.val ∘ β.symm)) (β x)

/-- Every identity is a property of one shared pair, including its boundary values. -/
def GaugePair.RealizesTheorem
    (P : GaugePair (n := n) V₁ V₂)
    (β : Diffeomorph (𝓡 n) (𝓡 n)
      ((𝓡∂ (n + 1)).boundary M₁) ((𝓡∂ (n + 1)).boundary M₂) ω)
    (g₁ : Metric (n := n) (M := M₁)) (g₂ : Metric (n := n) (M := M₂))
    (q₁ : M₁ → ℝ) (q₂ : M₂ → ℝ)
    (S₁ : DirichletSolver g₁ q₁) (S₂ : DirichletSolver g₂ q₂)
    (ν₁ : (x : (𝓡∂ (n + 1)).boundary M₁) →
      TangentSpace (𝓡∂ (n + 1)) (x : M₁)) : Prop :=
  (∀ x : (𝓡∂ (n + 1)).boundary M₁, ∀ hx : (x : M₁) ∈ V₁,
    let z : observedDomain (𝓡∂ (n + 1)) V₁ := ⟨x, Or.inr hx⟩
    (P.map z : M₂) = (β x : M₂) ∧ P.multiplier z = 1 ∧
      normalDerivative ν₁
        (extendFromOpen (observedDomain (𝓡∂ (n + 1)) V₁) P.multiplier) x = 0) ∧
  (∀ x : observedDomain (𝓡∂ (n + 1)) V₁,
    ∀ v w : TangentSpace (𝓡∂ (n + 1)) x,
      g₂.inner (P.map x)
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
            (fun z => (P.map z : M₂)) x v)
          (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
            (fun z => (P.map z : M₂)) x w) =
        Real.rpow (P.multiplier x) (4 / ((n + 1 : ℝ) - 2)) *
          g₁.inner x
            (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
              (fun z : observedDomain (𝓡∂ (n + 1)) V₁ => (z : M₁)) x v)
            (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
              (fun z : observedDomain (𝓡∂ (n + 1)) V₁ => (z : M₁)) x w)) ∧
  (∀ x : observedDomain (𝓡∂ (n + 1)) V₁,
    q₂ (P.map x) =
      Real.rpow (P.multiplier x) (-((n + 1 : ℝ) + 2) / ((n + 1 : ℝ) - 2)) *
        schrodinger g₁ q₁
          (extendFromOpen (observedDomain (𝓡∂ (n + 1)) V₁) P.multiplier) x) ∧
  (∀ f : BoundaryDatum (observedPatch (n := n) V₁),
    ∀ x : observedDomain (𝓡∂ (n + 1)) V₁,
      S₁.solve f.val x =
        P.multiplier x * S₂.solve (f.val ∘ β.symm) (P.map x))

end ConformalPoisson.MathlibOnly

end RefPart_Conclusion

noncomputable section RefPart_MainData

/-! The original analytic problems and the full target proposition. -/


open Set
open scoped Manifold ContDiff

namespace ConformalPoisson.MathlibOnly

variable {n : ℕ} {M M₁ M₂ : Type*}
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ω M]
  [IsManifold (𝓡∂ (n + 1)) ω M₁]
  [IsManifold (𝓡∂ (n + 1)) ω M₂]

/-- Real analyticity supplies smoothness of the same metric. -/
def Metric.toSmooth (g : Metric (n := n) (M := M) ω) : Metric (n := n) (M := M) :=
  { g with contMDiff := g.contMDiff.of_le (by decide) }

/-- The coefficients of the original nonresonant analytic boundary problem. -/
structure AnalyticProblem where
  metric : Metric (n := n) (M := M) ω
  potential : M → ℝ
  analytic_potential : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ω potential
  nonresonant : Nonresonant (metric.toSmooth) potential

def AnalyticProblem.smoothMetric (A : AnalyticProblem (n := n) (M := M)) :
    Metric (n := n) (M := M) :=
  A.metric.toSmooth

variable (A₁ : AnalyticProblem (n := n) (M := M₁))
  (A₂ : AnalyticProblem (n := n) (M := M₂))
  (V₁ : TopologicalSpace.Opens M₁) (V₂ : TopologicalSpace.Opens M₂)

/-- Exactly the shared analytic boundary, arbitrary nonempty patch and matching observations. -/
structure MatchingMeasurements where
  boundaryIdentification : Diffeomorph (𝓡 n) (𝓡 n)
    ((𝓡∂ (n + 1)).boundary M₁) ((𝓡∂ (n + 1)).boundary M₂) ω
  patches_match : ∀ x : (𝓡∂ (n + 1)).boundary M₁,
    (x : M₁) ∈ V₁ ↔ (boundaryIdentification x : M₂) ∈ V₂
  patch_nonempty : (observedPatch (n := n) V₁).Nonempty
  solver₁ : DirichletSolver A₁.smoothMetric A₁.potential
  solver₂ : DirichletSolver A₂.smoothMetric A₂.potential
  normal₁ : (x : (𝓡∂ (n + 1)).boundary M₁) →
    TangentSpace (𝓡∂ (n + 1)) (x : M₁)
  normal₂ : (x : (𝓡∂ (n + 1)).boundary M₂) →
    TangentSpace (𝓡∂ (n + 1)) (x : M₂)
  normal₁_spec : ∀ x, IsOutwardUnitNormal A₁.smoothMetric x (normal₁ x)
  normal₂_spec : ∀ x, IsOutwardUnitNormal A₂.smoothMetric x (normal₂ x)
  local_DN_equal : LocalDNMapsEqual V₁ boundaryIdentification
    A₁.smoothMetric A₂.smoothMetric A₁.potential A₂.potential
    solver₁ solver₂ normal₁ normal₂

/-- The conclusion sought under compactness, connectedness, n ≥ 2 and the analytical premises.
Here n is the boundary dimension, so the manifolds have dimension n + 1 ≥ 3. -/
def TheoremOneOneResult (D : MatchingMeasurements A₁ A₂ V₁ V₂) : Prop :=
  ∃! P : GaugePair (n := n) V₁ V₂,
    P.RealizesTheorem V₁ V₂ D.boundaryIdentification
      A₁.smoothMetric A₂.smoothMetric A₁.potential A₂.potential
      D.solver₁ D.solver₂ D.normal₁

end ConformalPoisson.MathlibOnly

end RefPart_MainData

namespace ConformalPoisson.MathlibOnly
variable {n : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [T2Space M₁] [T2Space M₂]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ω M₁] [IsManifold (𝓡∂ (n + 1)) ω M₂]

variable [CompactSpace M₁] [CompactSpace M₂]
  [MeasurableSpace M₁] [BorelSpace M₁] [MeasurableSpace M₂] [BorelSpace M₂]
  [MeasurableSpace ((𝓡∂ (n + 1)).boundary M₁)] [BorelSpace ((𝓡∂ (n + 1)).boundary M₁)]
  [MeasurableSpace ((𝓡∂ (n + 1)).boundary M₂)] [BorelSpace ((𝓡∂ (n + 1)).boundary M₂)]

/-- The exact public proposition of Conformal Poisson Theorem 1.1. -/
def Theorem11
    (_hn : 2 ≤ n)
    (_hconnected₁ : IsConnected (univ : Set M₁)) (_hconnected₂ : IsConnected (univ : Set M₂))
    (A₁ : AnalyticProblem (n := n) (M := M₁)) (A₂ : AnalyticProblem (n := n) (M := M₂))
    (V₁ : TopologicalSpace.Opens M₁) (V₂ : TopologicalSpace.Opens M₂)
    (D : MatchingMeasurements A₁ A₂ V₁ V₂) : Prop :=
  TheoremOneOneResult A₁ A₂ V₁ V₂ D
end ConformalPoisson.MathlibOnly
