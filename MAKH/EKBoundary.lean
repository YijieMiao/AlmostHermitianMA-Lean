module

public import MAKH.EKTransfer
public import MAKH.EKInterior

@[expose] public section
noncomputable section
open Matrix Metric Set
open scoped ContDiff Matrix.Norms.L2Operator MatrixOrder

namespace MAKH.Frozen

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- Only smooth operators and smooth boundary data. No estimate or interior
smoothness beyond twice continuous differentiability is included. -/
def SmoothDirichlet (d : Type*) [Fintype d] [DecidableEq d] (l L : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G → ContDiff ℝ ∞ G →
  ∀ w : EuclideanSpace ℝ d → ℝ, ContDiff ℝ ∞ w →
  ∃ v : EuclideanSpace ℝ d → ℝ, ContinuousOn v (closedBall 0 1) ∧
    (∀ y, ‖y‖ = 1 → w y = v y) ∧
    (∀ y ∈ ball (0:EuclideanSpace ℝ d) 1, ContDiffAt ℝ 2 v y ∧
      G (hessian (EuclideanSpace.basisFun d ℝ) v y) = 0)

omit [Nonempty d] in
/-- A uniform approximation of G is needed only at symmetric matrices.
No convergence of derivatives or Hessian bound is used here. -/
theorem residual_of_smooth (hd : SmoothDirichlet d l L)
    (happrox : ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ ε : ℝ, 0 < ε → ∃ H : Matrix d d ℝ → ℝ, UnitOperator l L H ∧ ContDiff ℝ ∞ H ∧
        ∀ A : Matrix d d ℝ, A.IsHermitian → |H A - G A| ≤ ε) :
    ApproximateDirichlet e l L l L := by
  intro G hG w hw _ ε hε
  obtain ⟨f,hf,he⟩ := smooth_boundary hw hε
  obtain ⟨H,hH,hsm,ha⟩ := happrox G hG ε hε
  obtain ⟨v,hv,hb,hv'⟩ := hd H hH hsm f hf
  refine ⟨H,v,hH,hv,?_,fun y hy => by rw [← hb y hy]; exact he y hy⟩
  intro y hy
  obtain ⟨hr,heq⟩ := hv' y hy
  refine ⟨hr,heq,?_⟩
  have hs : (hessian e v y).IsHermitian := by
    ext i j
    rw [conjTranspose_apply,star_trivial]
    exact hr.isSymmSndFDerivAt (by simp) (e j) (e i)
  simpa only [heq,zero_sub,abs_neg] using ha _ hs

/-- Without prescribing the boundary datum, the classical solvability
statement is equivalent to regularity of every continuous viscosity
solution on the closed ball. This direction uses the Perron construction. -/
theorem dirichlet_iff_regular (hl : 0 < l) :
    DirichletOnUnit e l L ↔
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ v : E → ℝ, ContinuousOn v (closedBall 0 1) → Perron.IsSubsolution e G v →
      Perron.IsSupersolution e G v → ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 v x := by
  constructor
  · exact fun h G hG _ hc hs ht x hx => (regular_of_dirichlet hl h hG hc hs ht x hx).1
  intro h G hG w hw
  obtain ⟨v,hc,hb,hs,ht,_⟩ := Perron.Smooth.dirichlet hl
    (fun P N hn => (hG.2.2.2 P N hn).1) hG.2.2.1 hG.1
    (hw.mono sphere_subset_closedBall) e hG.2.1
  refine ⟨v,hc,hb,?_⟩
  intro x hx
  have hv := h G hG v hc hs ht x hx
  exact ⟨hv,Perron.equation_at hs ht hx hv⟩

end MAKH.Frozen
