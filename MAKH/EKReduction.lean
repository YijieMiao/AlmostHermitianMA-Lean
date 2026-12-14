module

public import MAKH.EKBoundary
public import MAKH.EKMollify

@[expose] public section
open Matrix Metric Set
namespace MAKH.Frozen
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- The remaining solvability input can be restricted to smooth data and
smooth nonlinearities, without worsening either ellipticity constant. -/
theorem dirichlet_iff_smooth (hl : 0 < l) (hL : l ≤ L) :
    DirichletOnUnit e l L ↔ SmoothDirichlet d l L := by
  constructor
  · exact fun hd G hG _ w hw => hd G hG w hw.continuous.continuousOn
  intro hd
  exact dirichlet_of_residual hl hl hL (residual_of_smooth hd
    (fun _ hG _ hε => smooth_unit_approx hl hL hG hε))

theorem dirichlet_iff_approx (hl : 0 < l) (hL : l ≤ L) :
    DirichletOnUnit e l L ↔ ClassicalInteriorApprox e l L l L :=
  ⟨fun hd => interior_of_approximate_dirichlet e hl (residual_of_smooth
    ((dirichlet_iff_smooth hl hL).mp hd) (fun _ hG _ hε => smooth_unit_approx hl hL hG hε)),
    dirichlet_of_interior_approx hl hl hL⟩

/-- The constants in the classical estimate can be fixed even before
the smooth solvability hypothesis. The operator here may be nonsmooth. -/
theorem viscosity_ek_of_smooth (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧ (SmoothDirichlet d l L →
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ v : E → ℝ, ContinuousOn v (closedBall 0 1) →
        Perron.IsSubsolution e G v → Perron.IsSupersolution e G v →
        (∀ y ∈ closedBall (0:E) 1, |v y| ≤ 1) →
        (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 v x ∧ G (hessian e v x) = 0) ∧
        (∀ y ∈ ball (0:E) (1/2), ‖Jet.d2 v y‖ ≤ D ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 v y - Jet.d2 v z‖ ≤ D * ‖y-z‖^ν)) := by
  obtain ⟨D,ν,hD,hν,hek⟩ := classical_ek_interior (d:=d) hl hL
  refine ⟨D,ν,hD,hν,?_⟩
  intro hd G hG v hc hs ht hb
  have hreg := regular_of_dirichlet hl ((dirichlet_iff_smooth hl hL).mpr hd) hG hc hs ht
  exact ⟨hreg,hek G hG v hb hreg⟩

/-- Analytic inputs of the Dini iteration in real Euclidean charts. -/
theorem pde_of_smooth (hs : ∀ l L : ℝ, 0 < l → l ≤ L → SmoothDirichlet d l L) :
    ∀ l L : ℝ, 0 < l → l ≤ L → DirichletOnUnit e l L ∧
      ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit e l L D ν := by
  intro l L hl hL
  obtain ⟨D,ν,hD,hν,hek⟩ := classical_ek (d:=d) hl hL
  exact ⟨(dirichlet_iff_smooth hl hL).mpr (hs l L hl hL),D,ν,hD.le,hν,hek⟩

end MAKH.Frozen
