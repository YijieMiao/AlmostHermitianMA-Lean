module
public import MAKH.Dyadic
public import MAKH.FrozenChainPoint
public import MAKH.ViscIsometry
public import MAKH.Normalization

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
namespace MAKH.Frozen

/-- A Dini modulus on a finite interval controls arbitrary geometric
scales. The scales outside its domain incur just the oscillation bound. -/
theorem tail_scales {A B R τ : ℝ} {Ω : ℝ → ℝ}
    (_hB : 0 < B) (hR : 0 < R) (ht : 0 < τ) (ht' : τ < 1)
    (hm : MonotoneOn Ω (Icc 0 R)) (hz : Ω 0 = 0)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 R)) :
    ∃ μ : ℕ → ℝ, Summable μ ∧ ∀ i : ℕ, ∀ w : ℝ, |w| ≤ 2*A →
      (∀ t ∈ Icc 0 R, B*τ^i ≤ t → |w| ≤ Ω t) → |w| ≤ μ i := by
  have hn (t) (ht : t ∈ Ioc 0 R) : 0 ≤ Ω t :=
    hz ▸ hm ⟨le_rfl,hR.le⟩ (Ioc_subset_Icc_self ht) ht.1.le
  have hs := (dini_iff_summable_geometric hR ht ht' (hm.mono Ioc_subset_Icc_self) hn).mp hi
  obtain ⟨N,hN⟩ := ((tendsto_const_nhds (x:=B)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht')).eventually
      (gt_mem_nhds (by simpa using hR : B*0 < R)) |>.exists
  change B*τ^N < R at hN
  let μ := fun i : ℕ => if i < N then 2*A else Ω (R*τ^(i-N))
  refine ⟨μ,(summable_nat_add_iff N).mp ?_,?_⟩
  · simpa only [μ,Nat.not_lt.mpr (Nat.le_add_left N _),ite_false,Nat.add_sub_cancel] using hs
  intro i w hw h
  by_cases hi' : i < N
  · simpa only [μ,hi',ite_true] using hw
  simp only [μ,hi',ite_false]
  apply h
  · exact ⟨by positivity,mul_le_of_le_one_right hR.le (pow_le_one₀ ht.le ht'.le)⟩
  · calc
      _ = B*τ^N * τ^(i-N) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le (le_of_not_gt hi')]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN.le (by positivity)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The quadratic rescaling costs only one inverse radius on the gradient. -/
theorem period_gradient {s K : ℝ} (hs : 0 < s) {u : V → ℝ}
    (hg : ∀ x, ‖fderiv ℝ u x‖ ≤ K) (x : V) :
    ‖fderiv ℝ (fun y => u (s • y) / s^2) x‖ ≤ K/s := by
  have h : (fun y => u (s • y) / s^2) = (s^2)⁻¹ • (fun y => u (s • y)) := by
    ext y
    simp [div_eq_inv_mul]
  rw [h, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul,
    show (s^2)⁻¹*s = s⁻¹ by field_simp,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hg _) (by positivity)

end MAKH.Frozen
