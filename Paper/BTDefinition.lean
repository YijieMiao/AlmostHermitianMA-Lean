module

public import Paper.BTCofactors
public import Paper.BTSmoothUniqueness

/-! The local product by degree. In degree zero the density is one.
At a positive degree a smooth test g = p − q acts by transferring
its complex Hessian onto the preceding degree, multiplied by u.
The cutoff permits testing against a bounded, possibly discontinuous u
on the open ball. Both g and the lower measures live in the same ambient
space at every degree. -/

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E}
    {z : E} {R : ℝ} {u : E → ℝ}

set_option maxHeartbeats 1500000

/-- Distributional recursion in frame coordinates. The factor k+1 is
the derivative of the determinant along the radial direction. -/
def RecursiveProduct (J : E →L[ℝ] E) {n : ℕ} (v : Fin n → E) (z : E) (R : ℝ) (u : E → ℝ)
    (σ : Measure (ball z R)) : Prop :=
  Nat.rec (motive := fun k => (Fin k → E) → Measure (ball z R) → Prop)
    (fun _ σ => σ.Regular ∧ ∀ g : E → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ ball z R →
      (∫ x : ball z R, g x ∂σ) = ∫ x in closedBall z R, g x)
    (fun k lower w σ => σ.Regular ∧ ∀ g p q η : E → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ ball z R →
      SmoothPSH J p (closedBall z R) → SmoothPSH J q (closedBall z R) → g = p-q →
      Continuous η → tsupport η ⊆ ball z R → EqOn η 1 (tsupport g) →
      ∃ μ ν, Contraction J w z R p lower μ ∧
        Contraction J w z R q lower ν ∧
        ((k+1:ℕ):ℝ) * (∫ x : ball z R, g x ∂σ) =
        (∫ x : ball z R, η x * u x ∂μ) - ∫ x : ball z R, η x * u x ∂ν)
    n v σ

theorem recursive_zero (v : Fin 0 → E) (σ : Measure (ball z R)) :
    RecursiveProduct J v z R u σ ↔ σ.Regular ∧ ∀ g : E → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ ball z R →
      (∫ x : ball z R, g x ∂σ) = ∫ x in closedBall z R, g x := Iff.rfl

theorem recursive_succ {k : ℕ} (w : Fin (k+1) → E) (σ : Measure (ball z R)) :
    RecursiveProduct J w z R u σ ↔ σ.Regular ∧ ∀ g p q η : E → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ ball z R →
      SmoothPSH J p (closedBall z R) → SmoothPSH J q (closedBall z R) → g = p-q →
      Continuous η → tsupport η ⊆ ball z R → EqOn η 1 (tsupport g) →
      ∃ μ ν, Contraction J w z R p (fun a τ => RecursiveProduct J a z R u τ) μ ∧
        Contraction J w z R q (fun a τ => RecursiveProduct J a z R u τ) ν ∧
        ((k+1:ℕ):ℝ) * (∫ x : ball z R, g x ∂σ) =
        (∫ x : ball z R, η x * u x ∂μ) - ∫ x : ball z R, η x * u x ∂ν := Iff.rfl

/-- The distributional recursion determines the same measure as any
decreasing smooth approximation. The latter is used only in the proof. -/
theorem represents_iff_recursive (hJ : ∀ X, J (J X) = -X) (v : Fin n → E) (hr : 0 < R)
    (hu : DecreasingPSH J z R u) (bu : BallBound z R u) (σ : Measure (ball z R)) :
    Represents J v z R u σ ↔ RecursiveProduct J v z R u σ := by
  induction n generalizing σ with
  | zero =>
    rw [recursive_zero]
    obtain ⟨w,hw⟩ := hu
    have hd (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ ball z R)
        {τ : Measure (ball z R)} (h : Represents J v z R u τ) :
        (∫ x : ball z R, g x ∂τ) = ∫ x in closedBall z R, g x := by
      apply tendsto_nhds_unique (h.2 w hw g hg.continuous hs)
      simpa only [density, Matrix.det_isEmpty, Complex.one_re, mul_one] using
        (tendsto_const_nhds (x:=∫ x in closedBall z R, g x) (f:=atTop (α:=ℕ)))
    refine ⟨fun h => ⟨h.1, fun g hg hs => hd g hg hs h⟩,fun h => ?_⟩
    obtain ⟨τ,hτ,_⟩ := exists_unique_measure hJ v hr ⟨w,hw⟩ bu
    have he := equal_on_smooth_tests h.1 hτ.1 fun g hg hs =>
      (h.2 g hg hs).trans (hd g hg hs hτ).symm
    exact he.symm ▸ hτ
  | succ k ih =>
    rw [recursive_succ]
    have hn : 0 < k+1 := Nat.succ_pos _
    constructor
    · intro h
      refine ⟨h.1,fun g p q η hg hs hp hq he hc hcs hη => ?_⟩
      obtain ⟨μ,ν,hm,hν,hi⟩ := h.recursion hJ hn hr hu bu hg hs hp hq he hc hcs hη
      exact ⟨μ,ν,(mixed_iff_contraction hJ hr hu bu hp ih).mp hm,
        (mixed_iff_contraction hJ hr hu bu hq ih).mp hν,hi⟩
    · intro h
      obtain ⟨τ,hτ,_⟩ := exists_unique_measure hJ v hr hu bu
      suffices σ = τ from this.symm ▸ hτ
      refine equal_on_smooth_tests h.1 hτ.1 fun g hg hs => ?_
      obtain ⟨p,q,hp,hq,he⟩ := test_span J (isCompact_closedBall z R) hg
      obtain ⟨η,hc,hcs,hη⟩ := test_cutoff hs
      obtain ⟨μ,ν,hm,hν,hi⟩ := h.2 g p q η hg hs hp hq he hc hcs hη
      obtain ⟨μ',ν',hm',hν',hi'⟩ := hτ.recursion hJ hn hr hu bu hg hs hp hq he hc hcs hη
      have em := (exists_unique_mixed hJ hn v hr hu hp.bounded.1 bu hp.bounded.2).unique
        ((mixed_iff_contraction hJ hr hu bu hp ih).mpr hm) hm'
      have en := (exists_unique_mixed hJ hn v hr hu hq.bounded.1 bu hq.bounded.2).unique
        ((mixed_iff_contraction hJ hr hu bu hq ih).mpr hν) hν'
      rw [em,en] at hi
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') (hi.trans hi'.symm)

theorem exists_unique_recursive (hJ : ∀ X, J (J X) = -X) (v : Fin n → E) (hr : 0 < R)
    (hu : DecreasingPSH J z R u) (bu : BallBound z R u) :
    ∃! σ, RecursiveProduct J v z R u σ := by
  simp_rw [← represents_iff_recursive hJ v hr hu bu]
  exact exists_unique_measure hJ v hr hu bu

end MAKH.BT
