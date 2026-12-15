module
public import MAKH.Dyadic

/-! The two-sided dyadic estimate in the introduction. The integral is a
real integral only in the integrable case. The equivalence below covers
both the finite and the divergent cases. -/
@[expose] public section
open MeasureTheory Set
namespace MAKH.Numbered

theorem dyadic_dini_iff {Ω : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hm : MonotoneOn Ω (Ioc 0 r)) (hnn : ∀ t ∈ Ioc 0 r, 0 ≤ Ω t) :
    IntegrableOn (fun t => Ω t / t) (Ioc 0 r) ↔
      Summable (fun j : ℕ => Ω (r * (1/2)^j)) :=
  dini_iff_summable_geometric hr (by norm_num) (by norm_num) hm hnn

theorem dyadic_dini_bounds {Ω : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hm : MonotoneOn Ω (Ioc 0 r)) (hnn : ∀ t ∈ Ioc 0 r, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 r)) :
    Real.log 2 * (∑' j : ℕ, Ω (r * (1/2)^(j+1))) ≤ (∫ t in Ioc 0 r, Ω t / t) ∧
    (∫ t in Ioc 0 r, Ω t / t) ≤ Real.log 2 * (∑' j : ℕ, Ω (r * (1/2)^j)) := by
  let a (j : ℕ) := r * (1/2)^j
  have ap (j) : 0 < a j := by unfold a; positivity
  have aa : Antitone a := by
    apply antitone_nat_of_succ_le
    intro j
    rw [show a (j+1) = a j * (1/2) by unfold a; rw [pow_succ, mul_assoc]]
    exact mul_le_of_le_one_right (ap j).le (by norm_num)
  have ar (j) : a j ≤ r := (aa (Nat.zero_le j)).trans_eq (by simp [a])
  let s (j : ℕ) := Ioc (a (j+1)) (a j)
  have cover : ⋃ j, s j = Ioc 0 r := by
    ext t
    rw [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨(ap _).trans hj.1,hj.2.trans (ar _)⟩
    · intro ht
      obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near_of_lt_one (div_pos ht.1 hr)
        ((div_le_one hr).mpr ht.2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
      exact ⟨j, by unfold a; rw [mul_comm]; exact (lt_div_iff₀ hr).mp hj,
        by unfold a; rw [mul_comm]; exact (div_le_iff₀ hr).mp hj'⟩
  let J := fun j => ∫ t in s j, Ω t / t
  have hj : HasSum J (∫ t in Ioc 0 r, Ω t / t) := by
    rw [← cover] at hi ⊢
    exact hasSum_integral_iUnion (s:=s) (fun _ => measurableSet_Ioc)
      aa.pairwise_disjoint_on_Ioc_succ hi
  have shell (j) : Ω (a (j+1)) * Real.log 2 ≤ J j ∧ J j ≤ Ω (a j) * Real.log 2 := by
    have h := dini_annulus (ap (j+1)) (aa (Nat.le_succ j)) (ar j) hm
    have ratio : a j / a (j+1) = 2 := by
      apply (div_eq_iff (ap _).ne').mpr
      unfold a
      rw [pow_succ]
      ring
    rw [ratio] at h
    exact h
  have hu : Summable (fun j => Ω (a j)) := (dyadic_dini_iff hr hm hnn).mp hi
  have hl : Summable (fun j => Ω (a (j+1))) := (summable_nat_add_iff 1).mpr hu
  have low := (hl.mul_right (Real.log 2)).tsum_le_tsum (fun j => (shell j).1) hj.summable
  have high := hj.summable.tsum_le_tsum (fun j => (shell j).2) (hu.mul_right (Real.log 2))
  rw [tsum_mul_right, hj.tsum_eq, mul_comm] at low
  rw [tsum_mul_right, hj.tsum_eq, mul_comm] at high
  exact ⟨low,high⟩

end MAKH.Numbered
