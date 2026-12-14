module

public import MAKH.BTMeasure

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

variable {ψ P : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- A pluriharmonic change of local potential preserves every member's
density on the same ball, without any restriction of the radius. -/
theorem DecreasesTo.change_potential {w : ℕ → E → ℝ} (h : DecreasesTo J z R (u+ψ) w)
    (hJ : ∀ X, J (J X) = -X)
    (hψ : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ ψ x)
    (hP : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall z R, ∀ X Y, Chart.complexHessian (fun _ => J) P x X Y =
      Chart.complexHessian (fun _ => J) ψ x X Y) (v : Fin n → E) :
    DecreasesTo J z R (u+P) (fun j x => w j x - (ψ x - P x)) ∧
      ∀ j, ∀ x ∈ closedBall z R,
        density J v (fun y => w j y - (ψ y - P y)) x = density J v (w j) x := by
  have hh (j : ℕ) (x : E) (hx : x ∈ closedBall z R) (X Y : E) :
      Chart.complexHessian (fun _ => J) (fun y => w j y - (ψ y - P y)) x X Y =
        Chart.complexHessian (fun _ => J) (w j) x X Y := by
    have h1 : ContDiffAt ℝ 2 ψ x := (hψ x hx).of_le (by simp)
    have h2 : ContDiffAt ℝ 2 P x := (hP x hx).of_le (by simp)
    have h3 : ContDiffAt ℝ 2 (w j) x := (h.1 j x hx).1.of_le (by simp)
    rw [Chart.complexHessian_sub h3 (h1.sub h2) (differentiableAt_const J),
      Chart.complexHessian_sub h1 h2 (differentiableAt_const J),he x hx,sub_self,sub_zero]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j x hx
    have hc : ContDiffAt ℝ ∞ (fun y => w j y - (ψ y - P y)) x :=
      (h.1 j x hx).1.sub ((hψ x hx).sub (hP x hx))
    refine ⟨hc,fun X => ?_⟩
    rw [← levi_constant (hc.of_le (by simp)) hJ,hh j x hx,
      levi_constant ((h.1 j x hx).1.of_le (by simp)) hJ]
    exact (h.1 j x hx).2 X
  · intro x hx i j hij
    exact sub_le_sub_right (h.2.1 x hx hij) _
  · intro x hx
    have ht := (h.2.2 x hx).sub_const (ψ x - P x)
    have heq : (u+ψ) x - (ψ x - P x) = (u+P) x := by
      simp only [Pi.add_apply]
      ring
    rw [heq] at ht
    exact ht
  · intro j x hx
    simp only [density,matrix,hh j x hx]

/-- The same regular Borel measure represents both local expressions. -/
theorem Represents.change_potential {μ : Measure (ball z R)} (h : Represents J v z R (u+ψ) μ)
    (hJ : ∀ X, J (J X) = -X)
    (hψ : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ ψ x)
    (hP : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall z R, ∀ X Y, Chart.complexHessian (fun _ => J) P x X Y =
      Chart.complexHessian (fun _ => J) ψ x X Y) :
    Represents J v z R (u+P) μ := by
  refine ⟨h.1,fun w hw g hg hs => ?_⟩
  obtain ⟨hl,hd⟩ := hw.change_potential hJ hP hψ
    (fun x hx X Y => (he x hx X Y).symm) v
  exact (h.2 _ hl g hg hs).congr' (Eventually.of_forall fun j =>
    setIntegral_congr_fun measurableSet_closedBall fun x hx => congrArg (g x * ·) (hd j x hx))

theorem Approx.change_potential (h : Approx J v z R (u+ψ) f)
    (hJ : ∀ X, J (J X) = -X)
    (hψ : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ ψ x)
    (hP : ∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall z R, ∀ X Y, Chart.complexHessian (fun _ => J) P x X Y =
      Chart.complexHessian (fun _ => J) ψ x X Y) :
    Approx J v z R (u+P) f := by
  obtain ⟨w,B,hw,ha,hb,ht,hv⟩ := h
  have hh : DecreasesTo J z R (u+ψ) w := ⟨hw,ha,ht⟩
  obtain ⟨hl,hd⟩ := hh.change_potential hJ hψ hP he v
  have hc : ContinuousOn (fun x => ψ x - P x) (closedBall z R) :=
    fun x hx => ((hψ x hx).sub (hP x hx)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn hc
  refine ⟨_,B+C,hl.1,hl.2.1,fun j x hx => ?_,hl.2.2,fun g hg hs => ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hb j x hx) (by simpa using hC x hx))
  · exact (hv g hg hs).congr' (Eventually.of_forall fun j =>
      setIntegral_congr_fun measurableSet_closedBall fun x hx =>
        congrArg (g x * ·) (hd j x hx).symm)

end MAKH.BT
