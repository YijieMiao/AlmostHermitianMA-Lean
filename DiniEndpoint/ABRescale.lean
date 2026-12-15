module

public import DiniEndpoint.ABRescaleLog
public import DiniEndpoint.ABSharpScales

/-! Diagonal deformation of a Hermitian form at the center and
positivity after the anisotropic rescaling of §9. -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.ABSharp
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

section Diagonal
variable {n : ℕ} (i₀ : Fin n) {s t : ℝ}

def dilation (s : ℝ) (i : Fin n) : ℝ :=
  if i = i₀ then s ^ (1-1/(n:ℝ)) else s ^ (-1/(n:ℝ))

def diagonalForm (γ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => (γ i : ℂ)

def stretched (s : ℝ) (γ : Fin n → ℝ) :=
  diagonalForm fun i => dilation i₀ s i * γ i

def rescaling (s : ℝ) :=
  diagonalForm fun i => √((dilation i₀ s i)⁻¹)

theorem dilation_pos (hs : 0 < s) (i : Fin n) : 0 < dilation i₀ s i := by
  unfold dilation
  split <;> positivity

theorem dilation_prod (hn : 2 ≤ n) (hs : 0 < s) : ∏ i, dilation i₀ s i = 1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have he : ∏ i ∈ Finset.univ.erase i₀, dilation i₀ s i =
      ∏ _i ∈ Finset.univ.erase i₀, s ^ (-1/(n:ℝ)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [dilation,(Finset.mem_erase.mp hi).1]
  rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]
  simpa [dilation] using volume_identity hn hs

theorem diagonal_det (γ : Fin n → ℝ) : (diagonalForm γ).det = ↑(∏ i, γ i) := by
  simp [diagonalForm, Matrix.det_diagonal]

theorem det_stretched (hn : 2 ≤ n) (hs : 0 < s) (γ : Fin n → ℝ) :
    (stretched i₀ s γ).det = (diagonalForm γ).det := by
  rw [stretched, diagonal_det, diagonal_det, Finset.prod_mul_distrib, dilation_prod i₀ hn hs, one_mul]

theorem det_rescaling (hn : 2 ≤ n) (hs : 0 < s) : (rescaling i₀ s).det = 1 := by
  rw [rescaling,diagonal_det,
    ← Real.sqrt_prod _ (fun i _ => (inv_pos.mpr (dilation_pos i₀ hs i)).le),
    Finset.prod_inv_distrib,dilation_prod i₀ hn hs]
  simp

theorem rescaling_pos (hs : 0 < s) : (rescaling i₀ s).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  apply Complex.pos_iff.mpr
  exact ⟨Real.sqrt_pos.mpr (inv_pos.mpr (dilation_pos i₀ hs i)),rfl⟩

theorem rescaling_cancel (hs : 0 < s) (γ : Fin n → ℝ) :
    rescaling i₀ s * stretched i₀ s γ * rescaling i₀ s = diagonalForm γ := by
  simp only [rescaling,stretched,diagonalForm,diagonal_mul_diagonal]
  congr 1
  funext i
  have hd := dilation_pos i₀ hs i
  have h : √((dilation i₀ s i)⁻¹) * (dilation i₀ s i * γ i) * √((dilation i₀ s i)⁻¹)
      = γ i := by
    rw [mul_right_comm,Real.mul_self_sqrt (inv_pos.mpr hd).le,inv_mul_cancel_left₀ hd.ne']
  simp only [← Complex.ofReal_mul,h]

theorem diagonal_upper {γ : Fin n → ℝ} {a : ℝ} (h : ∀ i, γ i ≤ a) :
    diagonalForm γ ≤ a • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [diagonalForm,Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  apply sub_nonneg.mpr
  apply Complex.le_def.mpr
  simpa [Complex.smul_re, Complex.smul_im] using h i

theorem diagonal_lower {γ : Fin n → ℝ} {a : ℝ} (h : ∀ i, a ≤ γ i) :
    a • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ diagonalForm γ := by
  rw [diagonalForm,Matrix.le_iff, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  apply sub_nonneg.mpr
  apply Complex.le_def.mpr
  simpa [Complex.smul_re, Complex.smul_im] using h i

theorem rescaling_norm (hs : 1 ≤ s) : ‖rescaling i₀ s‖^2 ≤ s ^ (1/(n:ℝ)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have he : star (rescaling i₀ s) * rescaling i₀ s =
      diagonalForm (fun i => (dilation i₀ s i)⁻¹) := by
    rw [Matrix.star_eq_conjTranspose,(rescaling_pos i₀ hs0).isHermitian.eq]
    simp only [rescaling,diagonalForm,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (inv_pos.mpr (dilation_pos i₀ hs0 i)).le]
  rw [pow_two,← CStarRing.norm_star_mul_self, CStarAlgebra.norm_le_iff_le_algebraMap _
    (Real.rpow_nonneg hs0.le _) (star_mul_self_nonneg _),Algebra.algebraMap_eq_smul_one,he]
  apply diagonal_upper
  intro i
  unfold dilation
  split <;> rw [← Real.rpow_neg hs0.le] <;>
    exact Real.rpow_le_rpow_of_exponent_le hs (by first | linarith | rw [neg_div,neg_neg])

theorem rescaled_norm (hs : 1 ≤ s) (X : Matrix (Fin n) (Fin n) ℂ) :
    ‖rescaling i₀ s * X * rescaling i₀ s‖ ≤ s ^ (1/(n:ℝ)) * ‖X‖ := by
  let W := rescaling i₀ s
  calc
    _ ≤ ‖W‖ * ‖X‖ * ‖W‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖W‖^2 * ‖X‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rescaling_norm i₀ hs) (norm_nonneg _)

theorem frozen_zero (hn : 2 ≤ n) (hs : 0 < s) (ht : 0 < t) (γ : Fin n → ℝ)
    {E : Matrix (Fin n) (Fin n) ℂ}
    (he : E = rescaling i₀ s * (stretched i₀ t γ - stretched i₀ s γ) * rescaling i₀ s) :
    inc (logIncrementMap (diagonalForm γ)) 0 E = 0 := by
  simp only [inc,logIncrementMap,zero_add,add_zero,he,mul_sub,sub_mul,rescaling_cancel i₀ hs,
    add_sub_cancel,Matrix.det_mul,det_rescaling i₀ hn hs,det_stretched i₀ hn ht,one_mul,mul_one]
  ring


theorem rescaled_positive {Γ X : Matrix (Fin n) (Fin n) ℂ} {a : ℝ}
    (ha : 0 < a) (hΓ : a • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ Γ)
    (hx : X.IsHermitian) (hX : ‖X‖ ≤ a/4) :
    (3*a/4) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ Γ + X ∧ (Γ+X).PosDef := by
  have hsa : IsSelfAdjoint X := hx.eq
  have hlow := hsa.neg_algebraMap_norm_le_self
  rw [Algebra.algebraMap_eq_smul_one, ← neg_smul] at hlow
  have hl : (3*a/4) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ Γ + X := by
    refine le_trans ?_ (add_le_add hΓ hlow)
    rw [← add_smul]
    exact smul_le_smul_of_nonneg_right (by linarith) Matrix.PosDef.one.posSemidef.nonneg
  refine ⟨hl,?_⟩
  simpa using (Matrix.PosDef.one.smul (by positivity : 0 < 3*a/4)).add_posSemidef
    (Matrix.le_iff.mp hl)

theorem positive_at_step {Γ H E K A : Matrix (Fin n) (Fin n) ℂ} {a : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hΓ : a • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ Γ)
    (hx : (H+E+K).IsHermitian) (hH : ‖H‖ ≤ a/8) (hE : ‖E‖ + ‖K‖ ≤ a/8)
    (hA : rescaling i₀ s * A * rescaling i₀ s = Γ + H + E + K) : A.PosDef := by
  have hw := rescaling_pos i₀ hs
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff hw.isUnit).mp
  rw [Matrix.star_eq_conjTranspose,hw.isHermitian.eq,hA,add_assoc Γ H E,add_assoc Γ]
  refine (rescaled_positive ha hΓ hx ?_).2
  exact (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans (by linarith))

theorem rescaling_bound (hs : 1 ≤ s) {ρ δ C : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ C)
    {H E K : Matrix (Fin n) (Fin n) ℂ}
    (hh : ‖H‖ ≤ C * ρ * (1 + s^(1-1/(n:ℝ)) + s^(1-1/(n:ℝ))))
    (he : ‖E‖ ≤ C * δ * s^(-1/(n:ℝ)))
    (hk : ‖K‖ ≤ 2*C * ρ * δ * s^(-1/(n:ℝ))) :
    ‖rescaling i₀ s * H * rescaling i₀ s‖ ≤ 3*C*ρ*s ∧
    ‖rescaling i₀ s * E * rescaling i₀ s‖ ≤ C*δ ∧
    ‖rescaling i₀ s * K * rescaling i₀ s‖ ≤ 2*C*ρ*δ := by
  have hs0 := zero_lt_one.trans_le hs
  have hp := (Real.rpow_pos_of_pos hs0 (1/(n:ℝ))).le
  have h1 : s^(1/(n:ℝ)) * s^(1-1/(n:ℝ)) = s := by
    rw [← Real.rpow_add hs0,add_sub_cancel,Real.rpow_one]
  have h2 : s^(1/(n:ℝ)) * s^(-1/(n:ℝ)) = 1 := by
    rw [← Real.rpow_add hs0,neg_div,add_neg_cancel,Real.rpow_zero]
  refine ⟨(rescaled_norm i₀ hs H).trans ((mul_le_mul_of_nonneg_left hh hp).trans ?_),
    (rescaled_norm i₀ hs E).trans ((mul_le_mul_of_nonneg_left he hp).trans ?_),
    (rescaled_norm i₀ hs K).trans ((mul_le_mul_of_nonneg_left hk hp).trans ?_)⟩
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := i₀.isLt; omega)
    have h : s^(1/(n:ℝ)) ≤ s := by
      exact (Real.rpow_le_rpow_of_exponent_le hs
        (show 1/(n:ℝ) ≤ 1 from (div_le_one (by linarith)).mpr hn)).trans (Real.rpow_one s).le
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ C*ρ by positivity),
      congrArg (fun x => C*ρ*x) h1]
  · exact le_of_eq (by rw [mul_left_comm, h2,mul_one])
  · exact le_of_eq (by rw [mul_left_comm, h2,mul_one])


/-- Dividing the two successive masses gives the sharp power of s in
the increment estimate, without a derivative at the origin. -/
theorem dilation_increment (hs : 1 ≤ s) (hst : s ≤ t) (i : Fin n) :
    |dilation i₀ t i - dilation i₀ s i| ≤ (t-s)*s^(-1/(n:ℝ)) := by
  have hs0 := zero_lt_one.trans_le hs
  have ht0 := hs0.trans_le hst
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := i₀.isLt; omega)
  have hα : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn)
  have h₁ : s^(1-1/(n:ℝ)) ≤ t^(1-1/(n:ℝ)) := Real.rpow_le_rpow hs0.le hst hα
  have h₂ : t^(-1/(n:ℝ)) ≤ s^(-1/(n:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hs0 hst (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hp (z : ℝ) (hz : 0 < z) : z^(1-1/(n:ℝ)) = z*z^(-1/(n:ℝ)) := by
    rw [sub_eq_add_neg,Real.rpow_add hz,Real.rpow_one,neg_div]
  unfold dilation
  split
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁),hp t ht0,hp s hs0,sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_left h₂ ht0.le) le_rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂),neg_sub]
    rw [hp t ht0,hp s hs0] at h₁
    refine le_trans (le_mul_of_one_le_left (sub_nonneg.mpr h₂) (hs.trans hst)) ?_
    linarith

theorem diagonal_norm {γ : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |γ i| ≤ a) :
    ‖diagonalForm γ‖ ≤ a := by
  rw [← sq_le_sq₀ (norm_nonneg _) ha,pow_two,← CStarRing.norm_star_mul_self,
    CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg a) (star_mul_self_nonneg _),
    Algebra.algebraMap_eq_smul_one]
  have hh : (diagonalForm γ).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    simp
  rw [Matrix.star_eq_conjTranspose,hh.eq]
  have he : diagonalForm γ * diagonalForm γ = diagonalForm (fun i => γ i ^ 2) := by
    simp only [diagonalForm, Matrix.diagonal_mul_diagonal, pow_two, Complex.ofReal_mul]
  rw [he]
  exact diagonal_upper (fun i => (sq_le_sq.mpr ((h i).trans (le_abs_self _))))

theorem stretched_increment (hs : 1 ≤ s) (hst : s ≤ t)
    (γ : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) (hg : ∀ i, |γ i| ≤ a) :
    ‖stretched i₀ t γ - stretched i₀ s γ‖ ≤ a * (t-s) * s ^ (-1/(n:ℝ)) := by
  have he : stretched i₀ t γ - stretched i₀ s γ =
      diagonalForm (fun i => (dilation i₀ t i - dilation i₀ s i) * γ i) := by
    simp only [stretched,diagonalForm,Matrix.diagonal_sub,sub_mul,
      Complex.ofReal_sub]
  rw [he]
  have hs0 := zero_lt_one.trans_le hs
  have hst0 := sub_nonneg.mpr hst
  apply diagonal_norm (by positivity)
  intro i
  rw [abs_mul,mul_assoc a,mul_comm a]
  exact mul_le_mul (dilation_increment i₀ hs hst i) (hg i) (abs_nonneg _)
    (by positivity)

end Diagonal
end MAKH.ABSharp
