module

public import MAKH.CTWSolveContinuous
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.CTW
variable {d : Type*} [Fintype d]
local notation "V" => EuclideanSpace ℝ d

/-- Coordinate action of a second order operator without zeroth order part. -/
def jetEval (a : Matrix d d ℝ) (b : V) (f : V → ℝ) (x : V) : ℝ :=
  let e := EuclideanSpace.basisFun d ℝ
  (∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ f) x (e i) (e j)) + fderiv ℝ f x b

theorem jetEval_germ (a : Matrix d d ℝ) (b : V) {f g : V → ℝ} {x : V}
    (he : f =ᶠ[𝓝 x] g) : jetEval a b f x = jetEval a b g x := by
  unfold jetEval
  rw [(he.fderiv (𝕜:=ℝ)).fderiv_eq,he.fderiv_eq]

private def pr (i : d) : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : d => ℝ) i

private theorem jet_pr (a : Matrix d d ℝ) (b x : V) (i : d) :
    jetEval a b (pr i) x = b i := by
  have hd : fderiv ℝ (pr i) = fun _ => pr i := funext fun _ => (pr i).fderiv
  unfold jetEval
  rw [hd]
  simp [pr]

private theorem d2_pr (x u v : V) (i j : d) :
    fderiv ℝ (fderiv ℝ ((⇑(pr i)) * (⇑(pr j)))) x u v = u i * v j + u j * v i := by
  have hd : fderiv ℝ ((⇑(pr i)) * (⇑(pr j))) =
      (fun y => (pr i) y • pr j) + (fun y => (pr j) y • pr i) := by
    funext y
    rw [fderiv_mul (pr i).differentiableAt (pr j).differentiableAt,
        (pr i).fderiv,(pr j).fderiv,Pi.add_apply]
  rw [hd, fderiv_add ((pr i).differentiableAt.smul_const (pr j))
      ((pr j).differentiableAt.smul_const (pr i)),
    fderiv_smul_const (pr i).differentiableAt,fderiv_smul_const (pr j).differentiableAt,
    (pr i).fderiv,(pr j).fderiv]
  simp [pr]

variable [DecidableEq d]
private theorem jet_prod (a : Matrix d d ℝ) (ha : a.PosDef) (b x : V) (i j : d) :
    jetEval a b (⇑(pr i) * ⇑(pr j)) x = 2*a i j + (x i*b j + x j*b i) := by
  have hs : a j i = a i j := ha.isHermitian.apply i j
  unfold jetEval
  simp only [d2_pr, fderiv_mul (pr i).differentiableAt (pr j).differentiableAt,
    (pr i).fderiv,(pr j).fderiv,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    mul_add,Finset.sum_add_distrib]
  simp [EuclideanSpace.basisFun_apply, pr, mul_ite, hs,
    two_mul]

/-- Recover the actual matrix entries and drift by testing linear and
quadratic polynomials. No smoothness of the selected frame is needed. -/
theorem jet_smooth {x : V} {a : V → Matrix d d ℝ} {b : V → V}
    (ha : ∀ᶠ z in 𝓝 x, (a z).PosDef)
    (h : ∀ u : V → ℝ, ContDiff ℝ ∞ u →
      ContDiffAt ℝ ∞ (fun z => jetEval (a z) (b z) u z) x) :
    (∀ i j, ContDiffAt ℝ ∞ (fun z => a z i j) x) ∧ ContDiffAt ℝ ∞ b x := by
  have hb (i : d) : ContDiffAt ℝ ∞ (fun z => b z i) x := by
    simpa only [jet_pr] using h (pr i) (pr i).contDiff
  refine ⟨?_, (contDiffAt_piLp 2).mpr hb⟩
  intro i j
  have h₁ := h _ ((pr i).contDiff.mul (pr j).contDiff)
  have h₂ := ((pr i).contDiff.contDiffAt.mul (hb j)).add
    ((pr j).contDiff.contDiffAt.mul (hb i))
  apply ((h₁.sub h₂).div_const 2).congr_of_eventuallyEq
  filter_upwards [ha] with y hy
  change a y i j = (jetEval _ _ (⇑(pr i) * ⇑(pr j)) _ - (y i*b y j + y j*b y i))/2
  rw [jet_prod _ hy]
  ring

end MAKH.CTW
