module

public import MAKH.BTWeakExist
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open scoped CompactlySupported
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A test on an open set has a unique continuous extension supported
inside that set. Here the extension is explicitly zero off the set. -/
theorem extend_test {s : Set E} (hs : IsOpen s) (g : C_c(↥s, ℝ)) :
    ∃ f : E → ℝ, Continuous f ∧ tsupport f ⊆ s ∧ ∀ x : s, f x = g x := by
  classical
  let f : E → ℝ := fun x => if h : x ∈ s then g ⟨x,h⟩ else 0
  have he (x : s) : f x = g x := by simp [f,x.2]
  have hc : ContinuousOn f s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (map_continuous g).congr fun x => (he x).symm
  let K : Set E := (Subtype.val : s → E) '' tsupport g
  have hK : IsCompact K := g.hasCompactSupport.image continuous_subtype_val
  have hks : K ⊆ s := by rintro _ ⟨x,_,rfl⟩; exact x.2
  have hsup : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    change f x ≠ 0 at hx
    by_cases h : x ∈ s
    · exact ⟨⟨x,h⟩,subset_tsupport g (by simpa [f,h] using hx),rfl⟩
    · simp [f,h] at hx
  refine ⟨f,continuous_iff_continuousAt.mpr fun x => ?_,hsup.trans hks,he⟩
  by_cases h : x ∈ s
  · exact hc.continuousAt (hs.mem_nhds h)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from fun hx => h (hks hx))]
      with y hy
    exact (show f y = 0 from Classical.byContradiction fun hne => hy (hsup (subset_tsupport f hne))).symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem restrict_test {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    ∃ φ : C_c(↥(ball z R), ℝ), ∀ x : ball z R, φ x = g x := by
  let s := ball z R
  have hk : IsCompact (tsupport g) :=
    (isCompact_closedBall z R).of_isClosed_subset (isClosed_tsupport g)
      (hs.trans ball_subset_closedBall)
  have hp : IsCompact ((Subtype.val : s → E) ⁻¹' tsupport g) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hk
      (by rw [Subtype.range_val]; exact hs)
  let h : s → ℝ := fun x => g x
  have hh : HasCompactSupport h :=
    hp.of_isClosed_subset (isClosed_tsupport h) (closure_minimal
      (fun _ hy => subset_tsupport g hy) hp.isClosed)
  exact ⟨⟨⟨h,hg.comp continuous_subtype_val⟩,hh⟩,fun _ => rfl⟩

end MAKH.BT
