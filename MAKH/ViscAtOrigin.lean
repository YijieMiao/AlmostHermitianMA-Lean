module
public import MAKH.ViscCluster
public import MAKH.ViscInteriorSemiconcave
@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix TauCeti.PDE
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron
variable {d : Type*} [Fintype d] [DecidableEq d] {l L k R S M : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {x : EuclideanSpace ℝ d} {f : EuclideanSpace ℝ d → ℝ}

variable [Nonempty d] {N : ℕ} {v : Fin N → EuclideanSpace ℝ d}
  {G : Matrix d d ℝ → ℝ} {u : EuclideanSpace ℝ d → ℝ} {A K ε : ℝ}
  {U : ℕ → EuclideanSpace ℝ d → ℝ}

local notation "Hess" => E →L[ℝ] E →L[ℝ] ℝ


/-- Local C² follows by transferring only upper bounds on central differences
to smooth subsolutions. No quantitative speed of approximation is needed. -/
theorem of_transfers (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    (hb : ∀ x ∈ ball (0:E) 1, |u x| ≤ 1)
    (hU : ∀ n, ContDiff ℝ 2 (U n))
    (hu : ∀ x ∈ ball (0:E) (1/8), Tendsto (fun n => U n x) atTop (𝓝 (u x)))
    (hpos : ∀ n, ∀ y ∈ ball (0:E) (1/8), 0 ≤ G (hessian e (U n) y))
    (hlift : ∀ x ∈ ball (0:E) (1/8), Transfers x u U) :
    ∀ x ∈ ball (0:E) (1/8), ContDiffAt ℝ 2 u x := by
  obtain ⟨K,hK,h⟩ := ViscInterior.viscosity_semiconcave e hl hL
  exact contDiffAt_of_hess_cauchy isOpen_ball (fun n _ _ => (hU n).contDiffAt) hu
    (fun x hx => cluster hl hL hG hc hs ht hK (h G hG u hc hs ht hb)
      hU hpos hx (hlift x hx))
end MAKH.Regularize
