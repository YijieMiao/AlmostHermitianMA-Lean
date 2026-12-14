module

public import MAKH.BTWeakExtend

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The strict slack is fixed before passing to the approximation index. -/
theorem eventually_below {K : Set E} {w : ℕ → E → ℝ} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K) (hq : ContinuousOn q K)
    (hm : ∀ x ∈ K, Antitone (fun j => w j x))
    (ht : ∀ x ∈ K, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hle : ∀ x ∈ K, u x ≤ q x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K, w j x ≤ q x + ε := by
  classical
  let A (j : ℕ) := {x : K | w j x < q x + ε}
  have ho (j : ℕ) : IsOpen (A j) :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (hw j))
      ((continuousOn_iff_continuous_domRestrict.mp hq).add continuous_const)
  have hc : (univ : Set K) ⊆ ⋃ j, A j := by
    intro x _
    obtain ⟨j,hj⟩ := ((ht x x.2).eventually
      (gt_mem_nhds (lt_add_of_le_of_pos (hle x x.2) hε))).exists
    exact mem_iUnion.mpr ⟨j,hj⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover A ho hc
  filter_upwards [eventually_ge_atTop (s.sup id)] with j hj
  intro x hx
  obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨x,hx⟩ : K)))
  exact (hm x hx ((Finset.le_sup (f := id) hk).trans hj)).trans
    (le_of_lt (show w k x < q x + ε from hxk))

/-- On a fixed compact set, common finite mass bounds the psh probes
from below, including probes of arbitrary sign. -/
theorem tests_bddBelow {K : Set E} (hK : IsCompact K) {d : ℕ → E → ℝ}
    (hd : ∀ j, ContinuousOn (d j) K) (hp : ∀ j, ∀ x ∈ K, 0 ≤ d j x)
    (hm : ∀ j, (∫ x in K, d j x) = ∫ x in K, d 0 x)
    (hq : ContinuousOn q K) :
    BddBelow (range fun j => ∫ x in K, q x*d j x) := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hq
  refine ⟨(-B) * (∫ x in K, d 0 x), ?_⟩
  rintro _ ⟨j,rfl⟩
  rw [← hm j,← integral_const_mul]
  exact setIntegral_mono_on (((hd j).const_mul (-B)).integrableOn_compact hK)
    ((hq.mul (hd j)).integrableOn_compact hK) hK.measurableSet
    fun x hx => mul_le_mul_of_nonneg_right (abs_le.mp (hB x hx)).1 (hp j x hx)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A fixed member of the first family is shifted upward before comparing
it to the second family. The shift is removed before the first limit. -/
theorem inf_test_le {K : Set E} {w b : ℕ → E → ℝ} (hK : IsCompact K)
    (hw : ∀ j, ContinuousOn (w j) K) (hb : ∀ j, ContinuousOn (b j) K)
    (hm : ∀ x ∈ K, Antitone (fun j => w j x))
    (hm' : ∀ x ∈ K, Antitone (fun j => b j x))
    (ht : ∀ x ∈ K, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (ht' : ∀ x ∈ K, Tendsto (fun j => b j x) atTop (𝓝 (u x)))
    {A : ℕ → ℝ} {B : ℕ → ℝ → ℝ}
    (hA : BddBelow (range A)) (hB : ∀ j, ContinuousAt (B j) 0)
    (hle : ∀ j k, ∀ ε ∈ Icc (0:ℝ) 1, (∀ x ∈ K, w k x ≤ b j x + ε) → A k ≤ B j ε) :
    (⨅ k, A k) ≤ ⨅ j, B j 0 := by
  apply le_ciInf
  intro j
  have hu (x : E) (hx : x ∈ K) : u x ≤ b j x :=
    le_of_tendsto (ht' x hx) ((eventually_ge_atTop j).mono fun _ h => hm' x hx h)
  apply ge_of_tendsto ((hB j).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with ε hε
  obtain ⟨k,hk⟩ := (eventually_below hK hw (hb j) hm ht hu hε.1).exists
  exact (ciInf_le hA k).trans (hle j k ε ⟨hε.1.le,hε.2.le⟩ hk)

end MAKH.BT
