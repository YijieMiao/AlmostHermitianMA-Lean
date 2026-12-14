module

public import MAKH.Projection
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Hermitian linear algebra at one point

We start with an **arbitrary** real inner product space. A real-linear
endomorphism J squaring to minus the identity defines a complex scalar action.
If J is an isometry the original real norm is precisely the complex Hilbert norm.
The local complex structure used here is constructed explicitly and does not
install global instances on the underlying real vector space.

The real indexing convention is (e₁,…,eₙ,Je₁,…,Jeₙ), matching MAKH.Chart.
-/

noncomputable section

open scoped RealInnerProductSpace ComplexConjugate

namespace MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section ComplexStructure

variable (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
  (horth : ∀ x, ‖J x‖ = ‖x‖)

include horth in
theorem inner_J_J (x y : E) : ⟪J x, J y⟫ = ⟪x, y⟫ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) J).mp horth x y

include hJJ horth in
theorem inner_J_skew (x y : E) : ⟪J x, y⟫ = -⟪x, J y⟫ := by
  have h := inner_J_J J horth x (J y)
  rw [hJJ, inner_neg_right] at h
  linarith only [h]

include hJJ horth in
theorem inner_J_self (x : E) : ⟪J x, x⟫ = 0 := by
  have hs := inner_J_skew J hJJ horth x x
  rw [real_inner_comm (J x) x] at hs
  linarith

/-- Multiplication by a + i b acts by a Id + b J. -/
def complexAction (z : ℂ) (x : E) : E := z.re • x + z.im • J x

theorem action_I (x : E) : complexAction J Complex.I x = J x := by
  simp [complexAction]

theorem action_real (r : ℝ) (x : E) : complexAction J (r : ℂ) x = r • x := by
  simp [complexAction]

include hJJ in
theorem action_mul (z w : ℂ) (x : E) :
    complexAction J (z * w) x = complexAction J z (complexAction J w x) := by
  simp only [complexAction, Complex.mul_re, Complex.mul_im, map_add, map_smul, hJJ]
  module

/-- Complex vector space structure at a point, constructed without a choice of basis. -/
@[instance_reducible] def complexModule (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x) : Module ℂ E where
  smul := complexAction J
  one_smul x := by change complexAction J 1 x = x; simp [complexAction]
  mul_smul z w x := action_mul J hJJ z w x
  smul_add z x y := by
    change complexAction J z (x + y) = complexAction J z x + complexAction J z y
    simp only [complexAction, map_add, smul_add]
    abel
  smul_zero z := by change complexAction J z 0 = 0; simp [complexAction]
  add_smul z w x := by
    change complexAction J (z + w) x = complexAction J z x + complexAction J w x
    simp only [complexAction, Complex.add_re, Complex.add_im, add_smul]
    abel
  zero_smul x := by change complexAction J 0 x = 0; simp [complexAction]

theorem scalarTower (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x) :
    letI := complexModule J hJJ
    IsScalarTower ℝ ℂ E := by
  let := complexModule J hJJ
  constructor
  intro a z x
  change complexAction J (a • z) x = a • complexAction J z x
  simp only [complexAction, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  module

include hJJ horth in
theorem action_norm (z : ℂ) (x : E) : ‖complexAction J z x‖ = ‖z‖ * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq, complexAction, inner_add_add_self, mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_J_J J horth,
    inner_J_self J hJJ horth, real_inner_comm (J x) x]
  rw [real_inner_self_eq_norm_sq]
  ring

/-- Hermitian pairing, conjugate linear in the first slot in Mathlib's convention. -/
def hermitian (x y : E) : ℂ := ⟨⟪x, y⟫, ⟪J x, y⟫⟩

include hJJ horth in
theorem hermitian_symm (x y : E) : conj (hermitian J y x) = hermitian J x y := by
  apply Complex.ext
  · exact real_inner_comm x y
  · change -⟪J y, x⟫ = ⟪J x, y⟫
    rw [inner_J_skew J hJJ horth x y, real_inner_comm x (J y)]

theorem hermitian_add (x y z : E) :
    hermitian J (x + y) z = hermitian J x z + hermitian J y z := by
  apply Complex.ext <;> simp [hermitian, inner_add_left]

include hJJ in
theorem hermitian_smul (x y : E) (z : ℂ) :
    hermitian J (complexAction J z x) y = conj z * hermitian J x y := by
  apply Complex.ext <;> simp [hermitian, complexAction, hJJ, inner_add_left, real_inner_smul_left]

/-- The real and complex inner products use exactly the same norm. -/
@[instance_reducible] def complexInner (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
    (horth : ∀ x, ‖J x‖ = ‖x‖) : InnerProductSpace ℂ E where
  toModule := complexModule J hJJ
  norm_smul_le z x := (action_norm J hJJ horth z x).le
  inner := hermitian J
  norm_sq_eq_re_inner x := (real_inner_self_eq_norm_sq x).symm
  conj_inner_symm := hermitian_symm J hJJ horth
  add_left := hermitian_add J
  smul_left := hermitian_smul J hJJ

end ComplexStructure

section Frames

variable (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
  (horth : ∀ x, ‖J x‖ = ‖x‖) {n : ℕ}

/-- Complex dimension is half of the original real dimension. In particular
even real dimension follows already from J² = -1. -/
theorem complex_dimension (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x) :
    letI := complexModule J hJJ
    Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
  let inst := complexModule J hJJ
  have ht : IsScalarTower ℝ ℂ E := scalarTower J hJJ
  have hℂ : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  rw [← Module.finrank_mul_finrank ℝ ℂ E, hℂ]

include hJJ in
theorem even_dimension : Even (Module.finrank ℝ E) := by
  rw [complex_dimension J hJJ]
  exact even_two_mul _

variable [FiniteDimensional ℝ E]

/-- Construct a complex orthonormal basis with the requested index type. -/
noncomputable def unitaryBasis (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
    (horth : ∀ x, ‖J x‖ = ‖x‖) (hd : Module.finrank ℝ E = 2 * n) :
    letI := complexInner J hJJ horth
    OrthonormalBasis (Fin n) ℂ E := by
  let inst := complexInner J hJJ horth
  have ht : IsScalarTower ℝ ℂ E := scalarTower J hJJ
  have hfin : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have hdim : Module.finrank ℂ E = n := by
    have he : Module.finrank ℝ E = 2 * Module.finrank ℂ E := complex_dimension J hJJ
    omega
  exact (stdOrthonormalBasis ℂ E).reindex (finCongr hdim)

include hJJ horth in
theorem exists_unitary (hd : Module.finrank ℝ E = 2 * n) :
    ∃ e : Fin n → E, ∀ i j, hermitian J (e i) (e j) = if i = j then 1 else 0 := by
  let inst := complexInner J hJJ horth
  let b : OrthonormalBasis (Fin n) ℂ E := unitaryBasis J hJJ horth hd
  exact ⟨b, orthonormal_iff_ite.mp b.orthonormal⟩

omit [FiniteDimensional ℝ E] in
include horth in
theorem real_orthonormal_of_unitary {e : Fin n → E}
    (he : ∀ i j, hermitian J (e i) (e j) = if i = j then 1 else 0) :
    Orthonormal ℝ (Sum.elim e (J ∘ e)) := by
  have h₁ (i j : Fin n) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
    simpa [hermitian, apply_ite Complex.re] using congrArg Complex.re (he i j)
  have h₂ (i j : Fin n) : ⟪J (e i), e j⟫ = 0 := by
    simpa [hermitian, apply_ite Complex.im] using congrArg Complex.im (he i j)
  have h₃ (i j : Fin n) : ⟪e i, J (e j)⟫ = 0 := by
    rw [real_inner_comm, h₂]
  apply orthonormal_iff_ite.mpr
  rintro (i | i) (j | j) <;> simp [h₁, h₂, h₃, inner_J_J J horth]

include hJJ horth in
/-- Existence of a real orthonormal frame (eᵢ, Jeᵢ) for every orthogonal J. -/
theorem exists_adapted (hd : Module.finrank ℝ E = 2 * n) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E, ∀ i, b (.inr i) = J (b (.inl i)) := by
  obtain ⟨e, he⟩ := exists_unitary J hJJ horth hd
  have hon := real_orthonormal_of_unitary J horth he
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ E := by
    simp [hd, two_mul]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨OrthonormalBasis.mk hon hsp.ge, fun i ↦ ?_⟩
  rw [OrthonormalBasis.coe_mk]
  rfl

end Frames

section Orientation

variable (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
  {n : ℕ}

/-- A real endomorphism commuting with J is complex linear. -/
def complexLinear (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
    (T : E →ₗ[ℝ] E) (hT : ∀ x, T (J x) = J (T x)) :
    letI := complexModule J hJJ
    E →ₗ[ℂ] E := by
  let inst := complexModule J hJJ
  refine { toFun := T, map_add' := map_add T, map_smul' := ?_ }
  intro z x
  change T (complexAction J z x) = complexAction J z (T x)
  rw [complexAction, map_add, map_smul, map_smul, hT, complexAction]

/-- The real determinant of a complex-linear map is |detℂ|². -/
theorem det_complexLinear (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
    (T : E →ₗ[ℝ] E) (hT : ∀ x, T (J x) = J (T x)) :
    letI := complexModule J hJJ
    T.det = ‖LinearMap.det (complexLinear J hJJ T hT)‖ ^ 2 := by
  let inst := complexModule J hJJ
  have ht : IsScalarTower ℝ ℂ E := scalarTower J hJJ
  let S : E →ₗ[ℂ] E := complexLinear J hJJ T hT
  change LinearMap.det (S.restrictScalars ℝ) = ‖S.det‖ ^ 2
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

include hJJ in
theorem det_nonneg (T : E →ₗ[ℝ] E) (hT : ∀ x, T (J x) = J (T x)) : 0 ≤ T.det := by
  rw [det_complexLinear J hJJ T hT]
  exact sq_nonneg _

include hJJ in
/-- Two adapted orthonormal bases always give the same orientation, including
in complex dimension zero. -/
theorem adapted_det (b c : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (hc : ∀ i, c (.inr i) = J (c (.inl i))) :
    b.toBasis.det c = 1 := by
  let T := (b.toBasis.equiv c.toBasis (Equiv.refl _)).toLinearMap
  have hT (i) : T (b i) = c i := by
    change (b.toBasis.equiv c.toBasis (Equiv.refl _)) (b.toBasis i) = c.toBasis i
    rw [Module.Basis.equiv_apply]
    rfl
  have hcomm : T.comp J.toLinearMap = J.toLinearMap.comp T := by
    apply b.toBasis.ext
    rintro (i | i)
    · change T (J (b (.inl i))) = J (T (b (.inl i)))
      rw [← hb, hT, hT, hc]
    · change T (J (b (.inr i))) = J (T (b (.inr i)))
      rw [hT, hb, hc, hJJ, hJJ, map_neg, hT]
  have hnon := det_nonneg J hJJ T (fun x ↦ LinearMap.congr_fun hcomm x)
  have he : b.toBasis.det c = T.det := by
    have hf : T ∘ b.toBasis = (c : (Fin n ⊕ Fin n) → E) := funext hT
    rw [← hf, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rcases b.det_to_matrix_orthonormalBasis_real c with h | h
  · exact h
  · linarith only [h, he, hnon]

include hJJ in
theorem adapted_orientation (b c : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (hc : ∀ i, c (.inr i) = J (c (.inl i))) :
    b.toBasis.orientation = c.toBasis.orientation := by
  rw [Module.Basis.orientation_eq_iff_det_pos, OrthonormalBasis.coe_toBasis,
    adapted_det J hJJ b c hb hc]
  exact zero_lt_one

end Orientation

section Volume

open MeasureTheory Module

variable (J : E →L[ℝ] E) (hJJ : ∀ x, J (J x) = -x)
  (horth : ∀ x, ‖J x‖ = ‖x‖) {n : ℕ}

include hJJ in
/-- The alternating top form in the grouped real indexing convention
is independent of the adapted orthonormal frame. -/
theorem adapted_volumeForm (b c : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (hc : ∀ i, c (.inr i) = J (c (.inl i))) :
    b.toBasis.det = c.toBasis.det := by
  have hh := b.toBasis.det.eq_smul_basis_det c.toBasis
  rwa [OrthonormalBasis.coe_toBasis, adapted_det J hJJ b c hb hc, one_smul] at hh

include hJJ horth in
/-- The resulting frame identifies the original volume with coordinate volume. -/
theorem exists_adapted_volume [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : finrank ℝ E = 2 * n) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E, (∀ i, b (.inr i) = J (b (.inl i))) ∧
      volume (parallelepiped b) = 1 ∧ MeasurePreserving b.repr volume volume := by
  obtain ⟨b, hb⟩ := exists_adapted J hJJ horth hd
  exact ⟨b, hb, b.volume_parallelepiped, b.measurePreserving_repr⟩

/-- Fundamental real form, with the paper's convention g(X,Y) = ω(X,JY). -/
def fundamental : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp J

include horth in
theorem fundamental_metric (X Y : E) : fundamental J X (J Y) = ⟪X, Y⟫ :=
  inner_J_J J horth X Y

include hJJ horth in
theorem fundamental_skew (X Y : E) : fundamental J X Y = -fundamental J Y X := by
  change ⟪J X, Y⟫ = -⟪J Y, X⟫
  rw [inner_J_skew J hJJ horth X Y, real_inner_comm X (J Y)]

include horth in
theorem fundamental_J (X Y : E) : fundamental J (J X) (J Y) = fundamental J X Y :=
  inner_J_J J horth (J X) Y

theorem dual_inner (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (i) (v : E) :
    b.toBasis.dualBasis i v = ⟪b i, v⟫ := by
  rw [Basis.dualBasis_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

include hJJ horth in
/-- Real evaluation of ω = ∑ dxᵢ ∧ dyᵢ in the adapted coframe. -/
theorem fundamental_coordinates (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (X Y : E) :
    ⟪J X, Y⟫ = ∑ i : Fin n,
      (b.toBasis.dualBasis (.inl i) X * b.toBasis.dualBasis (.inr i) Y -
       b.toBasis.dualBasis (.inr i) X * b.toBasis.dualBasis (.inl i) Y) := by
  rw [← b.sum_inner_mul_inner (J X) Y, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dual_inner, hb, inner_J_J J horth]
  rw [inner_J_skew J hJJ horth X, real_inner_comm _ X, real_inner_comm _ X]
  ring

end Volume

end MAKH.Intrinsic
