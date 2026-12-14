module

public import MAKH.BTCommonTests

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- Any two regularizations of the same bounded psh potential agree
asymptotically against all compactly supported interior tests. -/
theorem weak_independent (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) {w b : ℕ → E → ℝ}
    (hw : DecreasesTo J z R u w) (hb : DecreasesTo J z R u b)
    (hu : ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B)
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    Tendsto (fun j => (∫ x in closedBall z R, g x * density J v (w j) x) -
      ∫ x in closedBall z R, g x * density J v (b j) x) atTop (𝓝 0) := by
  have hcompact : IsCompact (tsupport g) :=
    (isCompact_closedBall z R).of_isClosed_subset (isClosed_tsupport g)
      (hs.trans ball_subset_closedBall)
  have hrad : ∃ r, 0 < r ∧ r < R ∧ tsupport g ⊆ closedBall z r := by
    by_cases h : (tsupport g).Nonempty
    · obtain ⟨x,hx,hm⟩ := hcompact.exists_isMaxOn h (f := fun y => dist y z)
        (continuous_id.dist continuous_const).continuousOn
      obtain ⟨r,hr,hrR⟩ := exists_between (mem_ball.mp (hs hx))
      exact ⟨r,dist_nonneg.trans_lt hr,hrR,
        fun y hy => mem_closedBall.mpr ((hm hy).trans hr.le)⟩
    · exact ⟨R/2,half_pos hR,half_lt_self hR,fun y hy => (h ⟨y,hy⟩).elim⟩
  obtain ⟨r,hr,hrR,hsub⟩ := hrad
  obtain ⟨A,hA⟩ := hw.uniform_bound hu
  obtain ⟨B,hB⟩ := hb.uniform_bound hu
  exact same_weak_limit hJ v hr hrR hw hb (B := max |A| |B|) (by positivity)
    (fun j x hx => (hA j x hx).trans ((le_abs_self _).trans (le_max_left _ _)))
    (fun j x hx => (hB j x hx).trans ((le_abs_self _).trans (le_max_right _ _))) hg hsub

/-- Checking the equation on one monotone regularization suffices. -/
theorem Approx.weakEquation (h : Approx J v z R u f) (hJ : ∀ X, J (J X) = -X)
    (hR : 0 < R) : WeakEquation J v z R u f := by
  have hu := h.bounded
  obtain ⟨w,_,hw,ha,_,ht,hv⟩ := h
  intro b hb g hg hs
  have he := weak_independent hJ v hR hb (w := b) (b := w) ⟨hw,ha,ht⟩ hu hg hs
  have he' := he.add (hv g hg hs)
  simp only [zero_add,sub_add_cancel] at he'
  exact he'

/-- Equivalence of the existential and universal formulations. The
universal formulation includes existence of a regularization explicitly,
so the equation cannot hold by quantification over the empty family. -/
theorem approx_iff (hJ : ∀ X, J (J X) = -X) (hR : 0 < R) :
    Approx J v z R u f ↔ (∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B) ∧
      DecreasingPSH J z R u ∧ WeakEquation J v z R u f := by
  constructor
  · intro h
    refine ⟨h.bounded,?_,h.weakEquation hJ hR⟩
    obtain ⟨w,_,hw,ha,_,ht,_⟩ := h
    exact ⟨w,hw,ha,ht⟩
  · rintro ⟨hb,hp,h⟩
    exact h.approx hp hb

end MAKH.BT
