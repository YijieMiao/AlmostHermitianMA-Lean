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

omit [MeasurableSpace E] [BorelSpace E] in
theorem boundary_strict {w : ℕ → E → ℝ}
    (hw : ∀ j, ContinuousOn (w j) (sphere z r))
    (hq : ContinuousOn q (sphere z r))
    (ha : ∀ x ∈ sphere z r, Antitone (fun j => w j x))
    (ht : ∀ x ∈ sphere z r, Tendsto (fun j => w j x) atTop (𝓝 (u x)))
    (hlt : ∀ x ∈ sphere z r, u x < q x) :
    ∀ᶠ j in atTop, ∀ x ∈ sphere z r, w j x < q x := by
  classical
  let S := sphere z r
  let A (j : ℕ) := {x : S | w j x < q x}
  have ho (j : ℕ) : IsOpen (A j) :=
    isOpen_lt (continuousOn_iff_continuous_domRestrict.mp (hw j))
      (continuousOn_iff_continuous_domRestrict.mp hq)
  have hc : (univ : Set S) ⊆ ⋃ j, A j := by
    intro x _
    obtain ⟨j,hj⟩ := ((ht x x.2).eventually (gt_mem_nhds (hlt x x.2))).exists
    exact mem_iUnion.mpr ⟨j,hj⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere z r)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover A ho hc
  filter_upwards [eventually_ge_atTop (s.sup id)] with j hj
  intro x hx
  obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨x,hx⟩ : S)))
  exact lt_of_le_of_lt (ha x hx ((Finset.le_sup (f := id) hk).trans hj)) hxk

/-- The sole test used for weak convergence is continuous across the
smaller sphere; no convergence against varying Borel sets is assumed. -/
theorem fixed_test {d : ℕ → E → ℝ} {w : E → ℝ} (hr : r < R)
    (hw : ContinuousOn w (closedBall z r)) (hq : ContinuousOn q (closedBall z r))
    (hlt : ∀ x ∈ sphere z r, w x < q x)
    (hweak : ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x in closedBall z R, g x * d j x) atTop
        (𝓝 (∫ x in closedBall z R, g x * f x))) :
    Tendsto (fun j => ∫ x in closedBall z r, (max (w x - q x) 0)^2 * d j x) atTop
      (𝓝 (∫ x in closedBall z r, (max (w x - q x) 0)^2 * f x)) := by
  let K := closedBall z r
  let b (x : E) := (max (w x - q x) 0)^2
  let g := K.indicator b
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ interior K
    · have h : ContinuousOn b K := (((hw.sub hq).sup (continuousOn_const (c := (0:ℝ)))).pow 2)
      exact (h.continuousAt (mem_interior_iff_mem_nhds.mp hx)).congr (by
        filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
        exact (indicator_of_mem hy b).symm)
    by_cases h : x ∈ K
    · have hx' : x ∈ frontier K :=
        ⟨subset_closure h,hx⟩
      have he := hlt x (frontier_closedBall_subset_sphere hx')
      have hu : ∀ᶠ y in 𝓝[K] x, w y < q y :=
        (hw x h).eventually_lt (hq x h) he
      apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [eventually_nhdsWithin_iff.mp hu] with y hy
      by_cases hy' : y ∈ K
      · simp [g,b,hy',max_eq_right (sub_nonpos.mpr (hy hy').le)]
      simp [g,hy']
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
    exact (indicator_of_notMem hy b).symm
  have hs : tsupport g ⊆ ball z R :=
    (closure_minimal (show Function.support g ⊆ K from fun x hx => by
      by_contra hh
      exact hx (indicator_of_notMem hh _))
      isClosed_closedBall).trans (closedBall_subset_ball hr)
  have he (a : E → ℝ) : (∫ x in closedBall z R, g x * a x) = ∫ x in K, b x * a x := by
    have hh : (fun x => g x * a x) = K.indicator (fun x => b x * a x) := by
      ext x
      by_cases hx : x ∈ K <;> simp [g,hx]
    rw [hh,integral_indicator measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall,
      inter_eq_left.mpr (closedBall_subset_closedBall hr.le)]
  simpa only [he] using hweak g hc hs

end MAKH.BT
