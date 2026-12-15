module
public import DiniEndpoint.ABDetRows

/-! Absorb both moving-frame third derivatives using the real spectral gain.
The top direction is separated before the transverse denominator is used. -/

@[expose] public section
noncomputable section
open Module
open scoped RealInnerProductSpace
namespace MAKH.AB.Largest.Spectrum
set_option maxHeartbeats 1800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : E →L[ℝ] E →L[ℝ] ℝ} (s : Spectrum S ι)
  {C ε : ℝ}
local notation "Tri" => E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ

private theorem slot_young {d : ℝ} (a b : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    2*b*a ≤ ε/2 * (a^2/d) + 2*d*b^2/ε := by
  field_simp
  nlinarith only [sq_nonneg (ε*a-2*d*b)]

theorem real_young (T : Tri) (X Z : E) (hl : 1 ≤ s.l s.k)
    (hε : 0 < ε) (hC : 0 ≤ C)
    (ha : ∀ i, -(C*s.l s.k) ≤ s.l i) (hz : ‖Z‖ ≤ C) :
    let V := s.e s.k
    let l := s.l s.k
    2 * T X V Z ≤ ε/2 * ((T X V V)^2/l + s.gain T X) +
      2 * (C+2) * C^2 * l/ε := by
  intro V l
  let d := fun i => if i=s.k then l else l-s.l i+1
  let a := fun i => T X V (s.e i)
  let b := fun i => ⟪s.e i,Z⟫
  have hd (i : ι) : 0 < d i := by
    unfold d l
    split <;> linarith only [hl,s.top i]
  have hd' (i : ι) : d i ≤ (C+2)*l := by
    unfold d l
    split <;> linarith only [hl,ha i,mul_nonneg hC (zero_le_one.trans hl)]
  have ha' : (∑ i, a i ^2/d i) = (T X V V)^2/l + s.gain T X := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s.k),add_comm]
    congr 1
    · simp only [d,a,ite_true,V]
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [d,a,ite_eq_right (Finset.mem_erase.mp hi).1,V,l]
  have hb : (∑ i, b i ^ 2) = ‖Z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← s.e.sum_inner_mul_inner]
    simp only [b,real_inner_comm Z,pow_two]
  have hh := congrArg (T X V) (s.e.sum_repr' Z)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  calc
    _ = ∑ i, 2*b i*a i := by rw [← hh,Finset.mul_sum]; simp only [b,a,mul_assoc]
    _ ≤ ∑ i, (ε/2 * (a i^2 / d i) + 2*((C+2)*l)*b i^2/ε) := by
      refine Finset.sum_le_sum fun i _ => (slot_young _ _ (hd i) hε).trans ?_
      gcongr
      exact hd' _
    _ = ε/2 * ((T X V V)^2/l + s.gain T X) + 2*((C+2)*l)*‖Z‖^2/ε := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,← Finset.mul_sum,ha',hb]
    _ ≤ ε/2 * ((T X V V)^2/l + s.gain T X) + 2*((C+2)*l)*C^2/ε := by
      have h0 : 0 ≤ l := zero_le_one.trans hl
      gcongr
    _ = _ := by ring

theorem mixed_young (T : Tri) (X Y Z W : E) (hl : 1 ≤ s.l s.k)
    (hε : 0 < ε) (hC : 0 ≤ C)
    (ha : ∀ i, -(C*s.l s.k) ≤ s.l i) (hz : ‖Z‖ ≤ C) (hw : ‖W‖ ≤ C) :
    let V := s.e s.k
    let l := s.l s.k
    2 * (T X V Z + T Y V W) / l ≤
      ε * (‖s.xi T X Y‖^2 / l^2 + U l s.transverse (s.d T X Y)) +
        4 * (C+2) * C^2 / ε := by
  intro V l
  have h₁ := s.real_young T X Z hl hε hC ha hz
  have h₂ := s.real_young T Y W hl hε hC ha hw
  dsimp only at h₁ h₂
  unfold xi V l
  have hl' := zero_lt_one.trans_le hl
  have h (a : ℝ) : a / s.l s.k ^ 2 * s.l s.k = a / s.l s.k := by field_simp
  rw [thirdRow_norm,s.gain_row,div_le_iff₀ hl',add_mul,mul_assoc ε,add_mul,
    div_mul_cancel₀ _ hl'.ne',h]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,mul_nonneg hε.le (s.gain_nonneg T X),mul_nonneg hε.le (s.gain_nonneg T Y)]

end MAKH.AB.Largest.Spectrum
