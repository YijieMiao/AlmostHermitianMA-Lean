module
public import MAKH.ViscAtOrigin
public import MAKH.ViscLift
public import MAKH.EKFull

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix
namespace MAKH.Frozen
open MAKH.Regularize MAKH.Perron
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- An autonomous concave equation with a continuous operator.
No boundary control, approximation, or smooth solvability input. -/
theorem viscosity_interior (hl : 0 < l) (hL : l ≤ L)
    {G : Matrix d d ℝ → ℝ} {u : E → ℝ} (hG : UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) :
    ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0 := by
  intro x hx
  obtain ⟨F,w,hF,hw,hws,hwt,hb,back⟩ := zoom_point hG hc hs ht hx
  obtain ⟨U,hU,hlim,hpos,htr⟩ := Regularize.lift hl hL hF hw hws
  have hreg := of_transfers hl hL hF hw hws hwt hb hU hlim hpos htr
  have hd := back (hreg 0 (mem_ball_self (by norm_num)))
  exact ⟨hd,equation_at hs ht hx hd⟩

/-- Classical solvability with continuous values prescribed only on the sphere. -/
theorem continuous_boundary (hl : 0 < l) (hL : l ≤ L)
    (G : Matrix d d ℝ → ℝ) (hG : UnitOperator l L G)
    (w : E → ℝ) (hw : ContinuousOn w (sphere 0 1)) :
    ∃ u : E → ℝ, ContinuousOn u (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → w y = u y) ∧
      (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) := by
  obtain ⟨u,hc,hb,hs,ht⟩ := Perron.dirichlet e G w hG.2.1 hG.2.2.1 hG.1 hl
    (fun P N hn => (hG.2.2.2 P N hn).1) hw
  exact ⟨u,hc,hb,viscosity_interior hl hL hG (hc.mono ball_subset_closedBall) hs ht⟩

theorem dirichlet_unit (hl : 0 < l) (hL : l ≤ L) : DirichletOnUnit e l L :=
  fun G hG w hw => continuous_boundary hl hL G hG w (hw.mono sphere_subset_closedBall)

theorem smooth_dirichlet (hl : 0 < l) (hL : l ≤ L) : SmoothDirichlet d l L :=
  fun G hG _ w hw => dirichlet_unit hl hL G hG w hw.continuous.continuousOn

/-- Both constant-coefficient inputs of the chart proof. -/
theorem frozen_pde (l L : ℝ) (hl : 0 < l) (hL : l ≤ L) :
    DirichletOnUnit e l L ∧ ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit e l L D ν := by
  obtain ⟨D,ν,hD,hν,hek⟩ := classical_ek (d:=d) hl hL
  exact ⟨dirichlet_unit hl hL,D,ν,hD.le,hν,hek⟩

/-- Interior Evans–Krylov with constants before the operator, solution and amplitude. -/
theorem viscosity_ek_full (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ (u : E → ℝ) (a : ℝ), 0 ≤ a → (∀ y ∈ closedBall (0:E) 1, |u y| ≤ a) →
        ContinuousOn u (ball 0 1) → IsSubsolution e G u → IsSupersolution e G u →
        (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) ∧
        ∀ y ∈ ball (0:E) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
          ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a * ‖y-z‖^ν := by
  obtain ⟨D,ν,hD,hν,h⟩ := classical_ek_full (d:=d) hl hL
  refine ⟨D,ν,hD,hν,?_⟩
  intro G hG u a ha hb hc hs ht
  have hr := viscosity_interior hl hL hG hc hs ht
  exact ⟨hr,h G hG u a ha hb hr⟩

end MAKH.Frozen
