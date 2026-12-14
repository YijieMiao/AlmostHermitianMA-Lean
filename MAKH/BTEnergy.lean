module

public import MAKH.BTWeak

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- Equal total masses and the smooth integration-by-parts inequality give
a quantitative error on every smaller measurable subset at once. -/
theorem energy_cost {w d : ℕ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K)
    (hd : ∀ j, ContinuousOn (d j) K)
    (hpos : ∀ j, ∀ x ∈ K, 0 ≤ d j x) (ha : ∀ x ∈ K, Antitone (fun j => w j x))
    {B : ℝ} (hb : ∀ j, ∀ x ∈ K, |w j x| ≤ B)
    (hm : ∀ j k, j ≤ k →
      (∫ x in K, d j x) = (∫ x in K, d k x) ∧
      (∫ x in K, (w j x - w k x) * d k x) ≤ (∫ x in K, w j x * d j x) -
        (∫ x in K, w k x * d k x)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ j k, j ≤ k → ∀ S ⊆ K, MeasurableSet S →
      (∫ x in S, (w j x - w k x) * d k x) ≤ e j := by
  let c (j : ℕ) := ∫ x in K, w j x * d j x
  have hbd : BddBelow (range c) := by
    refine ⟨(-B) * (∫ x in K, d 0 x), ?_⟩
    rintro _ ⟨j,rfl⟩
    rw [(hm 0 j (Nat.zero_le _)).1,← integral_const_mul]
    exact setIntegral_mono_on (((hd j).const_mul (-B)).integrableOn_compact hK)
      (((hw j).mul (hd j)).integrableOn_compact hK) hK.measurableSet
      fun x hx => mul_le_mul_of_nonneg_right (abs_le.mp (hb j x hx)).1 (hpos j x hx)
  have hp (j k : ℕ) (hjk : j ≤ k) (x : E) (hx : x ∈ K) : 0 ≤ (w j x - w k x)*d k x :=
    mul_nonneg (sub_nonneg.mpr (ha x hx hjk)) (hpos k x hx)
  have hc : Antitone c := by
    intro j k hjk
    exact sub_nonneg.mp ((setIntegral_nonneg hK.measurableSet (hp j k hjk)).trans (hm j k hjk).2)
  refine ⟨fun j => c j - ⨅ k, c k, ?_, ?_⟩
  · simpa only [sub_self] using (tendsto_atTop_ciInf hc hbd).sub_const (⨅ k, c k)
  intro j k hjk S hs _
  refine le_trans ?_ ((hm j k hjk).2.trans (sub_le_sub_left (ciInf_le hbd k) _))
  exact setIntegral_mono_set ((((hw j).sub (hw k)).mul (hd k)).integrableOn_compact hK)
    (ae_restrict_of_forall_mem hK.measurableSet (hp j k hjk)) (Eventually.of_forall hs)

end MAKH.BT
