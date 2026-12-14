module

public import MAKH.FrozenChainPDE

@[expose] public section

noncomputable section
open Matrix Set
open scoped Matrix.Norms.Elementwise NNReal

namespace MAKH.Frozen
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem dominate_entries (A : Matrix d d ℝ) (ha : A.IsHermitian) :
    (((Fintype.card d : ℝ)^2 * ‖A‖) • (1 : Matrix d d ℝ) - A).PosSemidef := by
  have hp := Matrix.PosSemidef.one.smul (n := d) (R := ℝ)
    (by positivity : 0 ≤ (Fintype.card d : ℝ)^2 * ‖A‖)
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.isHermitian.sub ha,?_⟩
  intro x
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Matrix.smul_mulVec,
    Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  have hb (i : d) : |x i| ^ 2 ≤ x ⬝ᵥ x := by
    rw [sq_abs,sq]
    exact Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have he (i j : d) : x i * (A i j * x j) ≤ ‖A‖ * (x ⬝ᵥ x) := by
    have ht : |x i| * |x j| ≤ x ⬝ᵥ x := by
      linarith only [hb i,hb j,sq_nonneg (|x i| - |x j|)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,mul_left_comm]
    have hh : |A i j| ≤ ‖A‖ := Matrix.norm_apply_le_norm A
    exact mul_le_mul hh ht (by positivity) (norm_nonneg _)
  calc
    _ ≤ ∑ _i : d, ∑ _j : d, ‖A‖ * (x ⬝ᵥ x) := by
      refine Finset.sum_le_sum fun i _ => ?_
      change x i * ∑ j, A i j * x j ≤ _
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => he i j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

omit [Fintype d] [DecidableEq d] in
/-- Real linear projection onto symmetric matrices, written using the adjoint. -/
def symmetricProjection : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ where
  toFun A := (1/2 : ℝ) • (A + Aᴴ)
  map_add' A B := by rw [conjTranspose_add,add_add_add_comm,smul_add]
  map_smul' c A := by
    simp only [RingHom.id_apply, conjTranspose_smul, star_trivial, ← smul_add]
    exact smul_comm _ _ _

omit [Fintype d] [DecidableEq d] in
theorem symmetricProjection_fixed {A : Matrix d d ℝ} (ha : A.IsHermitian) :
    symmetricProjection A = A := by
  change (1/2 : ℝ) • (A + Aᴴ) = A
  rw [ha.eq, ← two_smul ℝ,smul_smul]
  norm_num

omit [Fintype d] [DecidableEq d] in
theorem symmetricProjection_hermitian (A : Matrix d d ℝ) :
    (symmetricProjection A).IsHermitian := by
  change ((1/2 : ℝ) • (A + Aᴴ))ᴴ = _
  rw [conjTranspose_smul,star_trivial,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  rfl

variable {l L : ℝ} {G : Matrix d d ℝ → ℝ}

private theorem unit_lip_one (hl : 0 < l) (hG : UnitOperator l L G)
    {A B : Matrix d d ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    G A - G B ≤ (L * (Fintype.card d : ℝ)^3) * ‖A-B‖ := by
  let t := (Fintype.card d : ℝ)^2 * ‖A-B‖
  have hp : (t • (1 : Matrix d d ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by unfold t; positivity)
  have hn := dominate_entries _ (ha.sub hb)
  have h₁ := (hG.2.2.2 A _ hn).1
  have h₂ := (hG.2.2.2 B _ hp).2
  have he : A + (t • (1 : Matrix d d ℝ) - (A-B)) = B + t • 1 := by abel
  rw [he] at h₁
  rw [trace_smul,trace_one,smul_eq_mul] at h₂
  have hk : L * (t * Fintype.card d) = (L * (Fintype.card d : ℝ)^3) * ‖A-B‖ := by
    unfold t
    ring
  rw [hk] at h₂
  linarith only [h₁,h₂,mul_nonneg hl.le hn.trace_nonneg]

/-- The ellipticity bound implies global Lipschitz control after taking the
symmetric part. We use the entrywise sup norm. The cubic dimension factor
is sufficient and uniform over the entire family of operators. -/
theorem symmetricProjection_lipschitz (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G) :
    LipschitzWith ⟨L * (Fintype.card d : ℝ)^3, mul_nonneg (hl.le.trans hL) (by positivity)⟩
      (fun A => G (symmetricProjection A)) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [Real.dist_eq,dist_eq_norm]
  have hnorm : ‖symmetricProjection A - symmetricProjection B‖ ≤ ‖A-B‖ := by
    rw [← map_sub]
    change ‖(1/2 : ℝ) • ((A-B) + (A-B)ᴴ)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h := norm_add_le (A-B) (A-B)ᴴ
    rw [Matrix.norm_conjTranspose] at h
    linarith only [h]
  have h₁ := unit_lip_one hl hG (symmetricProjection_hermitian A) (symmetricProjection_hermitian B)
  have h₂ := unit_lip_one hl hG (symmetricProjection_hermitian B) (symmetricProjection_hermitian A)
  rw [norm_sub_rev] at h₂
  exact (abs_sub_le_iff.mpr ⟨h₁,h₂⟩).trans
    (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (hl.le.trans hL) (by positivity)))

/-- Symmetrization preserves the normalized equation and the exact
ellipticity constants on all positive semidefinite increments. -/
theorem symmetricProjection_unit (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G) :
    UnitOperator l L (fun A => G (symmetricProjection A)) := by
  refine ⟨by simp only [map_zero,hG.1], (symmetricProjection_lipschitz hl hL hG).continuous,
    ⟨convex_univ,?_⟩,?_⟩
  · intro A _ B _ a b ha hb hab
    simp only [map_add, map_smul]
    exact hG.2.2.1.2 (mem_univ _) (mem_univ _) ha hb hab
  · intro A N hn
    simp only [map_add,symmetricProjection_fixed hn.isHermitian]
    exact hG.2.2.2 _ _ hn

/-- One may use a uniformly continuous representative without imposing
any extra condition on the values of the input operator on skew matrices. -/
theorem exists_lipschitz_unit (hl : 0 < l) (hL : l ≤ L) {G : Matrix d d ℝ → ℝ}
    (hG : UnitOperator l L G) :
    ∃ H : Matrix d d ℝ → ℝ, UnitOperator l L H ∧ UniformContinuous H ∧
      ∀ Q : Matrix d d ℝ, Q.IsHermitian → H Q = G Q :=
  ⟨fun A => G (symmetricProjection A), symmetricProjection_unit hl hL hG,
    (symmetricProjection_lipschitz hl hL hG).uniformContinuous,
    fun _ h => congrArg G (symmetricProjection_fixed h)⟩

end MAKH.Frozen
