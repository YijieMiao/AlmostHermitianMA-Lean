module

public import MAKH.ViscInteriorCompare

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ

/-- The affine first endpoint can be chosen to maximize the full second
variation simultaneously in every direction of the other endpoint.
The cost ‖a‖² makes the linear problem nondegenerate. -/
theorem maximize_variation [FiniteDimensional ℝ V] (W B : Form)
    (hw : ∀ v w, W v w = W w v) (hb : ∀ v w, B v w = B w v)
    (h : ∀ v, W v v ≤ B v v) :
    ∃ M : V →L[ℝ] V, ∀ v a : V,
      W a a - B (a-v) (a-v) - ‖a‖^2 ≤
      W (M v) (M v) - B (M v-v) (M v-v) - ‖M v‖^2 := by
  let I : Form := innerSL ℝ
  let D : Form := B - W + I
  have de (v w : V) : D v w = B v w - W v w + ⟪v,w⟫ := rfl
  have dp (v) := show ‖v‖^2 ≤ D v v by rw [de,real_inner_self_eq_norm_sq]; linarith [h v]
  let J : (V →L[ℝ] ℝ) ≃ₗ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toLinearEquiv
  let C := J.toLinearMap.comp D.toLinearMap
  have hc : Function.Injective C := by
    rw [injective_iff_map_eq_zero C]
    intro v hv
    have hv' : D v = 0 := J.injective (hv.trans (map_zero J).symm)
    have he := dp v
    rw [hv',zero_apply] at he
    exact norm_eq_zero.mp (by nlinarith only [he])
  let U := LinearEquiv.ofInjectiveEndo C hc
  let M := (U.symm.toLinearMap.comp (J.toLinearMap.comp B.toLinearMap)).toContinuousLinearMap
  have hm (v) : D (M v) = B v := J.injective (U.apply_symm_apply (J (B v)))
  refine ⟨M,fun v a => ?_⟩
  have hD (v w : V) : D v w = D w v := by rw [de,de,hb,hw,real_inner_comm]
  have hpt := (sq_nonneg _).trans (dp (a-M v))
  simp only [map_sub,_root_.sub_apply,hD a (M v),hm] at hpt
  have ha (z : V) : W z z - B (z-v) (z-v) - ‖z‖^2 =
      2 * B v z - B v v - D z z := by
    simp only [map_sub,_root_.sub_apply,hb z v,de,real_inner_self_eq_norm_sq]
    ring
  rw [ha,ha,hm]
  linarith only [hpt]

variable [Fintype d]

/-- Matrix of a bilinear form in a real orthonormal basis. -/
def mat (e : OrthonormalBasis d ℝ V) (H : Form) : Matrix d d ℝ :=
  Matrix.of fun i j => H (e i) (e j)

theorem mat_psd (e : OrthonormalBasis d ℝ V) (H : Form)
    (hs : ∀ v w, H v w = H w v) (hp : ∀ v, 0 ≤ H v v) : (mat e H).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · ext i j
    rw [conjTranspose_apply,star_trivial]
    exact hs _ _
  · intro a
    have h := hp (∑ i, a i • e i)
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul] at h
    simp only [dotProduct,mulVec,star_trivial,mat,Matrix.of_apply,Finset.mul_sum] at h ⊢
    rw [Finset.sum_comm] at h
    simpa only [mul_left_comm, mul_comm,mul_assoc] using h

/-- A directional lower bound for a nonnegative form gives a lower bound
for its trace. A dimensional loss suffices here. -/
theorem direction_le_trace (e : OrthonormalBasis d ℝ V) (H : Form)
    (hs : ∀ v w, H v w = H w v) (hp : ∀ v, 0 ≤ H v v) (x : V) :
    H x x ≤ ‖x‖^2 * Fintype.card d * (mat e H).trace := by
  let z := fun i => e.repr x i • e i
  have hsum : ∑ i, z i = x := e.sum_repr x
  have hi (i : d) : H (z i) (z i) ≤ ‖x‖^2 * H (e i) (e i) := by
    have ha : |e.repr x i| ≤ ‖x‖ := by
      rw [e.repr_apply_apply]
      simpa [e.norm_eq_one i] using abs_real_inner_le_norm (e i) x
    simp only [z,map_smul,_root_.smul_apply,smul_eq_mul,← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2) (hp _)
  have hij (i j : d) : H (z i) (z j) ≤
      (‖x‖^2 * H (e i) (e i) + ‖x‖^2 * H (e j) (e j)) / 2 := by
    have h := hp (z i - z j)
    simp only [map_sub,_root_.sub_apply,hs (z j) (z i)] at h
    linarith only [hi i,hi j,h]
  have hx : H x x = ∑ i, ∑ j, H (z i) (z j) := by
    simp only [← map_sum,← _root_.sum_apply,hsum]
  rw [hx]
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hij i j))).trans ?_
  simp only [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mat,Matrix.trace,diag_apply,Matrix.of_apply]
  exact le_of_eq (by ring)

end MAKH.ViscInterior
