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

variable {a : ℕ → E → ℝ} {w : ℕ → ℕ → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- Two nested decreasing limits have a uniform upper barrier with
arbitrary strict slack. No uniform convergence is used. -/
theorem array_below
    (hw : ∀ j, DecreasesTo J z R (a j) (w j))
    (ha : ∀ x ∈ closedBall z R, Antitone (fun j => a j x))
    (ht : ∀ x ∈ closedBall z R, Tendsto (fun j => a j x) atTop (𝓝 (u x)))
    (hq : ContinuousOn q (closedBall z R)) (hle : ∀ x ∈ closedBall z R, u x ≤ q x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ k in atTop, ∀ x ∈ closedBall z R, w j k x ≤ q x + ε := by
  classical
  let K := closedBall z R
  let A (j : ℕ) := ⋃ k, {x : K | w j k x < q x + ε/2}
  have hc (j k : ℕ) : ContinuousOn (w j k) K :=
    fun x hx => ((hw j).1 k x hx).1.continuousAt.continuousWithinAt
  have ho (j : ℕ) : IsOpen (A j) := isOpen_iUnion fun k =>
    isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (hc j k))
      ((continuousOn_iff_continuous_domRestrict.mp hq).add continuous_const)
  have hu : (univ : Set K) ⊆ ⋃ j, A j := by
    intro x _
    obtain ⟨j,hj⟩ := ((ht x x.2).eventually
      (gt_mem_nhds (lt_add_of_le_of_pos (hle x x.2) (half_pos hε)))).exists
    obtain ⟨k,hk⟩ := (((hw j).2.2 x x.2).eventually (gt_mem_nhds hj)).exists
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨k,hk⟩⟩
  have hK : IsCompact K := isCompact_closedBall z R
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover A ho hu
  filter_upwards [eventually_ge_atTop (s.sup id)] with j hj
  have hb (x : E) (hx : x ∈ K) : a j x ≤ q x + ε/2 := by
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨x,hx⟩ : K)))
    obtain ⟨k,hk⟩ := mem_iUnion.mp hix
    have hk' : a i x ≤ w i k x :=
      le_of_tendsto ((hw i).2.2 x hx)
        ((eventually_ge_atTop k).mono fun _ h => (hw i).2.1 x hx h)
    exact (ha x hx ((Finset.le_sup (f := id) hi).trans hj)).trans
      (hk'.trans (le_of_lt (show w i k x < q x + ε/2 from hk)))
  filter_upwards [eventually_below (q := fun x => q x + ε/2) hK (hc j)
    (hq.add continuousOn_const) (hw j).2.1 (hw j).2.2 hb (half_pos hε)] with k hk
  exact fun x hx => (hk x hx).trans (by linarith)

end MAKH.BT
