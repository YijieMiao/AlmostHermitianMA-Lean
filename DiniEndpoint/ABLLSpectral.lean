module

public import DiniEndpoint.ABLLRay
public import MAKH.IntrinsicSpectrum

/-!
# The spectral correction at the top eigenvalue

The denominator is strictly positive even on the rest of the top eigenspace.
The correction is a linear function of the displacement in the base.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped ContDiff
namespace MAKH.AB.Largest

set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A diagonal presentation, with one specified index at the top. -/
structure Spectrum (S : E →L[ℝ] E →L[ℝ] ℝ) (ι : Type*) [Fintype ι] where
  e : OrthonormalBasis ι ℝ E
  l : ι → ℝ
  k : ι
  top : ∀ i, l i ≤ l k
  eigen : ∀ i Y, S (e i) Y = l i * inner ℝ (e i) Y

variable {S : E →L[ℝ] E →L[ℝ] ℝ} {A : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem exists_spectrum (hs : ∀ Y Z, S Y Z = S Z Y) {n : ℕ}
    (hd : Module.finrank ℝ E = n) (hn : 0 < n) :
    Nonempty (Spectrum S (Fin n)) := by
  have h := Intrinsic.raised_symmetric hs
  refine ⟨h.eigenvectorBasis hd,h.eigenvalues hd,⟨0,hn⟩,
    fun i => h.eigenvalues_antitone hd (show 0 ≤ i.val from Nat.zero_le _),?_⟩
  intro i Y
  rw [← Intrinsic.raised_inner,h.apply_eigenvectorBasis hd,real_inner_smul_left]
  rfl

namespace Spectrum
variable (s : Spectrum S ι)
omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem eval (i : ι) : S (s.e i) (s.e i) = s.l i := by
  rw [s.eigen,real_inner_self_eq_norm_sq,s.e.orthonormal.1 i]
  ring

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem upper (Y : E) : S Y Y ≤ s.l s.k * ‖Y‖^2 := by
  calc
    _ = S (∑ i, inner ℝ (s.e i) Y • s.e i) Y := by rw [s.e.sum_repr']
    _ = ∑ i, s.l i * (inner ℝ (s.e i) Y)^2 := by
      rw [map_sum,sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_apply,smul_eq_mul,s.eigen]
      ring
    _ ≤ ∑ i, s.l s.k * (inner ℝ (s.e i) Y)^2 := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (s.top i) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum,← real_inner_self_eq_norm_sq,← s.e.sum_inner_mul_inner]
      simp only [real_inner_comm Y,pow_two]

/-- Affine eigenvector correction in the transverse eigenspaces. -/
def correction (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ∑ i ∈ Finset.univ.erase s.k,
        (T X (s.e s.k) (s.e i)/(s.l s.k - s.l i + 1)) • s.e i
      map_add' := by
        intro X Y
        simp only [map_add,add_apply,add_div,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro r X
        simp only [map_smul,smul_apply,smul_eq_mul,RingHom.id_apply,
          Finset.smul_sum,smul_smul,mul_div_assoc] }

variable (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
theorem correction_apply (X : E) :
    s.correction T X = ∑ i ∈ Finset.univ.erase s.k,
      (T X (s.e s.k) (s.e i)/(s.l s.k - s.l i + 1)) • s.e i := rfl

theorem orthogonal (X : E) : inner ℝ (s.e s.k) (s.correction T X) = 0 := by
  rw [s.correction_apply,inner_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [real_inner_smul_right,orthonormal_iff_ite.mp s.e.orthonormal,
    ite_eq_right (Finset.mem_erase.mp hi).1.symm,mul_zero]

theorem component (X : E) (i : ι) (hi : i ∈ Finset.univ.erase s.k) :
    inner ℝ (s.e i) (s.correction T X) =
      T X (s.e s.k) (s.e i)/(s.l s.k - s.l i + 1) := by
  rw [s.correction_apply,inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,s.e.orthonormal.1 i]
    ring
  · intro j _ h
    rw [real_inner_smul_right,orthonormal_iff_ite.mp s.e.orthonormal,ite_eq_right h.symm,mul_zero]

/-- The positive transverse term before division by the top eigenvalue. -/
def gain (X : E) : ℝ := ∑ i ∈ Finset.univ.erase s.k,
      (T X (s.e s.k) (s.e i))^2/(s.l s.k - s.l i + 1)

omit [FiniteDimensional ℝ E] in
theorem gain_nonneg (X : E) : 0 ≤ s.gain T X := by
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (sq_nonneg _) (by linarith [s.top i])

theorem gain_eq (X : E) :
    T X (s.e s.k) (s.correction T X) = s.gain T X := by
  rw [s.correction_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  ring

theorem correction_loss (X : E) :
    S (s.correction T X) (s.correction T X) - (1 + s.l s.k) * ‖s.correction T X‖^2 =
      - s.gain T X := by
  let Y := s.correction T X
  change S (s.correction T X) Y - (1 + s.l s.k) * ‖Y‖^2 = _
  rw [← real_inner_self_eq_norm_sq]
  change S (s.correction T X) Y - (1 + s.l s.k) * inner ℝ (s.correction T X) Y = _
  rw [s.correction_apply,map_sum,sum_apply,sum_inner,Finset.mul_sum,← Finset.sum_sub_distrib,
    gain,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : inner ℝ (s.e i) Y = _ := s.component T X i hi
  rw [map_smul,smul_apply,smul_eq_mul,s.eigen,real_inner_smul_left,hc]
  have hp : 0 < s.l s.k - s.l i + 1 := by linarith [s.top i]
  field_simp
  ring

variable (d : Spectrum (A 0) ι)

/-- The shifted quotient touches the largest eigenvalue at the origin. -/
def support (A : E → E →L[ℝ] E →L[ℝ] ℝ) (d : Spectrum (A 0) ι) : E → ℝ :=
  lower A (d.e d.k) (d.correction (fderiv ℝ A 0))

theorem support_zero : d.support A 0 = d.l d.k := by rw [support,lower_zero,d.eval]

theorem support_le (a : E) :
    ∃ Y : E, ‖Y‖ = 1 ∧ d.support A a ≤ A a Y Y :=
  lower_le A (d.e.orthonormal.1 _) (d.orthogonal _) a

theorem support_smooth (hA : ContDiffAt ℝ ∞ A 0) :
    ContDiffAt ℝ ∞ (d.support A) 0 :=
  lower_smooth hA _ _

theorem support_jets (hA : ContDiffAt ℝ ∞ A 0) (hs : ∀ a Y Z, A a Y Z = A a Z Y)
    (X : E) :
    let V := d.e d.k
    let f := fun t : ℝ => d.support A (t • X)
    let h := fun t : ℝ => A (t • X) V V
    deriv f 0 = fderiv ℝ A 0 X V V ∧
    deriv (deriv f) 0 = deriv (deriv h) 0 + 2 * d.gain (fderiv ℝ A 0) X := by
  obtain ⟨h1,h2⟩ := lower_jets hA hs (d.e d.k) (d.correction (fderiv ℝ A 0)) X
  rw [d.eigen,d.orthogonal,mul_zero,mul_zero,add_zero] at h1
  rw [d.eval,d.gain_eq,d.correction_loss] at h2
  refine ⟨h1,h2.trans ?_⟩
  ring

theorem support_log_jets (hA : ContDiffAt ℝ ∞ A 0) (hs : ∀ a Y Z, A a Y Z = A a Z Y)
    (hp : 0 < d.l d.k) (X : E) :
    let V := d.e d.k
    let f := fun t : ℝ => Real.log (d.support A (t • X))
    let h := fun t : ℝ => A (t • X) V V
    deriv f 0 = fderiv ℝ A 0 X V V / d.l d.k ∧
    deriv (deriv f) 0 = (deriv (deriv h) 0 + 2 * d.gain (fderiv ℝ A 0) X) / d.l d.k -
      (fderiv ℝ A 0 X V V)^2 / (d.l d.k)^2 := by
  obtain ⟨h1,h2⟩ := d.support_jets hA hs X
  have h := log_jet (line_smooth (d.support_smooth hA) X) (by simp only [zero_smul,d.support_zero,hp])
  rw [h1,h2,zero_smul,d.support_zero] at h
  exact h

end Spectrum
end MAKH.AB.Largest
