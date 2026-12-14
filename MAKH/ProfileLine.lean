module

public import MAKH.Variance
public import MAKH.ProfileODE
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# A constant comparison velocity for the differentiated Euler equation

MA §3.4, lines 1596–1619. The Hilbert–Schmidt variance is expressed in the
same real orthonormal basis as in `MAKH.hs_variance_le_of_variations`.
We first construct a continuous inverse from the norm gap, then integrate
the error identity. There is no need for a common lower bound on the
eigenvalues of the Monge–Ampère matrices.
-/

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] {T : E →L[ℝ] E} {c : ℝ}

/-- Squared norm of a map applied to an arbitrary vector, bounded using
the squared Hilbert–Schmidt norm in a prescribed basis. -/
theorem apply_sq_le_hs (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (x : E) :
    ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑ i, ‖A (b i)‖ ^ 2 := by
  have he : A x = ∑ i, ⟪b i,x⟫ • A (b i) := by
    conv => lhs; rw [← b.sum_repr x]
    simp only [map_sum, map_smul, b.repr_apply_apply]
  have h := norm_sum_le Finset.univ (fun i => ⟪b i,x⟫ • A (b i))
  rw [← he] at h
  simp only [norm_smul, Real.norm_eq_abs] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |⟪b i,x⟫|) (fun i => ‖A (b i)‖)
  simpa only [sq_abs, b.sum_sq_inner_right] using hcs

/-- The inverse norm estimate in the form used on the difference of
the true and constant velocities. -/
theorem velocity_gap (hc : 0 < c) (hg : 2 * ‖T‖ ≤ c) (x : E) :
    ‖x‖ ≤ 2 / c * ‖c • x - T x‖ := by
  have hh := norm_sub_norm_le (c • x) (T x)
  rw [norm_smul, Real.norm_of_nonneg hc.le] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hh, T.le_opNorm x, mul_le_mul_of_nonneg_right hg (norm_nonneg x)]

/-- In finite dimension the norm gap gives a genuine inverse
with an explicit operator bound. -/
theorem velocity_inverse [FiniteDimensional ℝ E] (hc : 0 < c) (hg : 2 * ‖T‖ ≤ c) :
    ∃ U : E ≃L[ℝ] E, (∀ x, U x = c • x - T x) ∧
      ‖U.symm.toContinuousLinearMap‖ ≤ 2 / c := by
  let F := c • ContinuousLinearMap.id ℝ E - T
  have hi : Function.Injective F.toLinearMap := by
    intro x y he
    have hz : F (x-y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
    have hh := velocity_gap hc hg (x-y)
    change ‖x-y‖ ≤ 2 / c * ‖F (x-y)‖ at hh
    rw [hz, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  let U := (LinearEquiv.ofBijective F.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  refine ⟨U, fun _ => rfl, U.symm.toContinuousLinearMap.opNorm_le_bound (by positivity) ?_⟩
  intro x
  have h := velocity_gap hc hg (U.symm x)
  change ‖U.symm x‖ ≤ 2 / c * ‖U (U.symm x)‖ at h
  rw [U.apply_symm_apply] at h
  exact h

/-- Subtraction of the two Euler equations with the same right-hand side. -/
theorem velocity_difference {A : E →L[ℝ] E} {x v w : E}
    (hx : c • x - A x = w) (hv : c • v - T v = w) :
    c • (x-v) - T (x-v) = (A-T) x := by
  rw [smul_sub, map_sub, _root_.sub_apply]
  have he := hx.trans hv.symm
  rw [sub_eq_iff_eq_add.mp he]
  abel


/-- The pointwise error bound. The difference of the two Hessians is
applied to the actual derivative, so only a bound on that derivative
is needed to use the Hilbert–Schmidt variance. -/
theorem velocity_sq_le (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E}
    {x v : E} {d : ℝ} (hc : 0 < c) (hg : 2 * ‖T‖ ≤ c)
    (hd : ‖x‖ ≤ d) (he : c • (x-v) - T (x-v) = (A-T) x) :
    ‖x-v‖ ^ 2 ≤ (2/c*d) ^ 2 * ∑ i, ‖(A-T) (b i)‖ ^ 2 := by
  have hx := velocity_gap hc hg (x-v)
  rw [he] at hx
  refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_
  rw [mul_pow, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (apply_sq_le_hs b (A-T) x).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : ℝ → E →L[ℝ] E}
  {a : E} {p L B d e : ℝ} {h : ℝ → E}

/-- The average inherits the gap from the uniform pointwise bound on
the fiber Hessian on a probability space. -/
theorem mean_gap {M : ℝ} (hop : ∀ᵐ z ∂μ, ‖S z‖ ≤ M) (hg : 2 * M ≤ c) :
    2 * ‖∫ z, S z ∂μ‖ ≤ c := by
  have hb := norm_integral_le_of_norm_le (integrable_const (μ := μ) M) hop
  rw [integral_const, probReal_univ, one_smul] at hb
  exact (mul_le_mul_of_nonneg_left hb zero_le_two).trans hg

/-- MA §3.4. A constant comparison velocity exists and satisfies the
exact error identity and the squared L² bound. The variance hypothesis
is exactly in the form of Lemma 3.4. -/
theorem line_derivative [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)
    (hp : 0 < p) (hL : 0 < L) (hB : 0 ≤ B) (hS : MemLp S 2 μ)
    (hgap : 2 * ‖∫ y, S y ∂μ‖ ≤ p * L * (1+B))
    (hd : ∀ᵐ z ∂μ, ‖deriv h z‖ ≤ d)
    (hODE : ∀ᵐ z ∂μ, (p * L * (1+B)) • deriv h z - S z (deriv h z) = (p*L*B) • a)
    (hvar : √(∫ z, ∑ i, ‖(S z - ∫ y, S y ∂μ) (b i)‖ ^ 2 ∂μ) ≤ e) :
    ∃ v : E, (p * L * (1+B)) • v - (∫ y, S y ∂μ) v = (p*L*B) • a ∧
      (∀ᵐ z ∂μ, (p * L * (1+B)) • (deriv h z - v) - (∫ y, S y ∂μ) (deriv h z - v) =
        (S z - ∫ y, S y ∂μ) (deriv h z)) ∧
      (∫ z, ‖deriv h z - v‖ ^ 2 ∂μ) ≤ (2 / (p * L * (1+B)) * d * e) ^ 2 := by
  let T := ∫ y, S y ∂μ
  let c := p * L * (1+B)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨U,hU,_⟩ := velocity_inverse hc hgap
  let v := U.symm ((p*L*B) • a)
  have hv : c • v - T v = (p*L*B) • a := (hU v).symm.trans (U.apply_symm_apply _)
  have he : ∀ᵐ z ∂μ, c • (deriv h z - v) - T (deriv h z - v) = (S z - T) (deriv h z) :=
    hODE.mono fun _ hx => velocity_difference hx hv
  refine ⟨v,hv,he,?_⟩
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hh : MemLp (deriv h) 2 μ := MemLp.of_bound (aestronglyMeasurable_deriv h μ) d hd
  have hi : Integrable (fun z => ‖deriv h z - v‖ ^ 2) μ :=
    (hh.sub (memLp_const v)).norm.integrable_sq
  have hs (i : ι) : MemLp (fun z => (S z - T) (b i)) 2 μ :=
    (ContinuousLinearMap.apply ℝ E (b i)).comp_memLp' (hS.sub (memLp_const T))
  have hj : Integrable (fun z => ∑ i, ‖(S z-T) (b i)‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (hs i).norm.integrable_sq
  calc
    _ ≤ ∫ z, (2 / c * d) ^ 2 * ∑ i, ‖(S z - T) (b i)‖ ^ 2 ∂μ := by
      refine integral_mono_ae hi (hj.const_mul _) ?_
      filter_upwards [hd,he] with z hz hez
      exact velocity_sq_le b hc hgap hz hez
    _ ≤ (2 / c * d * e) ^ 2 := by
      rw [integral_const_mul, mul_pow (2 / c * d) e]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hvar).2 (sq_nonneg _)

end MAKH.Profile
