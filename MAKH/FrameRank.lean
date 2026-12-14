module

public import MAKH.FrameChange

@[expose] public section
open Matrix Set Filter Topology MAKH.Intrinsic
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype d] [DecidableEq d] {n : ℕ}

theorem columns_rank (e : OrthonormalBasis d ℝ V)
    (j : V →L[ℝ] V) (T : V ≃L[ℝ] V) (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V)
    (hb : ∀ i, b (.inr i) = frameJ T j (b (.inl i))) :
    Function.Injective (fun a => a ᵥ* frame (columns e j (fun i => T (b (.inl i))))) := by
  intro a c he
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := fun X => ∑ k, (a k - c k) * e.repr X k
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
  have hz (i : Fin n ⊕ Fin n) : f (T (b i)) = 0 := by
    have h := congrFun he i
    cases i <;> simp [Matrix.vecMul, dotProduct, columns, frame, hb, frameJ_apply] at h ⊢ <;>
      simp [f, sub_mul, Finset.sum_sub_distrib, h]
  have hzero (X : V) : f X = 0 := by
    have h₀ := b.sum_repr (T.symm X)
    have h := congrArg (fun Y => f (T Y)) h₀
    simpa [map_sum,hz] using h.symm
  ext k
  have hh := hzero (e k)
  simpa [f,PiLp.single_apply,sub_eq_zero] using hh

omit [DecidableEq d] in
theorem columns_cont (e : OrthonormalBasis d ℝ V) {J : V → V →L[ℝ] V} {x : V}
    (hJ : ContinuousAt J x) (v : Fin n → V) :
    ContinuousAt (fun z => columns e (J z) v) x := by
  have hc : Continuous (fun j : V →L[ℝ] V => columns e j v) := by
    apply continuous_matrix
    intro k i
    have hi : Continuous (fun j : V →L[ℝ] V => e.repr (j (v i)) k) := by fun_prop
    convert (continuous_const (y := ((e.repr (v i) k : ℝ):ℂ))).add
      ((Complex.continuous_ofReal.comp hi.neg).mul (continuous_const (y:=Complex.I))) using 1
    funext j
    exact (Complex.re_add_im (columns e j v k i)).symm
  exact hc.continuousAt.comp hJ

omit [InnerProductSpace ℝ V] in
theorem rank_near {W : V → Matrix d (Fin n) ℂ} {x : V} (hw : ContinuousAt W x)
    (hi : Function.Injective (fun a => a ᵥ* frame (W x))) :
    ∀ᶠ z in 𝓝 x, Function.Injective (fun a => a ᵥ* frame (W z)) := by
  have hgram : Continuous (gram : Matrix d (Fin n) ℂ → Matrix d d ℝ) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_map Complex.continuous_re
  have hp : 0 < (gram (W x)).det := by
    rw [gram_frame]
    exact (Matrix.PosDef.mul_conjTranspose_self _ hi).det_pos
  filter_upwards [(hgram.matrix_det.continuousAt.comp hw).eventually (lt_mem_nhds hp)] with z hz
  have hu := Matrix.vecMul_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (gram (W z))).mpr (isUnit_iff_ne_zero.mpr
      (show 0 < (gram (W z)).det from hz).ne'))
  intro a b he
  apply hu
  dsimp only at he ⊢
  rw [gram_frame,← vecMul_vecMul,← vecMul_vecMul,he]

end MAKH.Frozen
