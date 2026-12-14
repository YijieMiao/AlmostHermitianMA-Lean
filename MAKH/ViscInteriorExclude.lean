module

public import MAKH.ViscInteriorEndpoint

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Matrix Set Metric
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype d] [DecidableEq d] [FiniteDimensional ℝ V]
    {G : Matrix d d ℝ → ℝ} {u w : V → ℝ} {x y p : V} {l L K A : ℝ}

/-- At a doubled local maximum away from the diagonal, synchronous endpoint
motion gives a nonnegative matrix. Opposite endpoint motion bounds its
trace from below. Ellipticity then contradicts the choice of K. -/
theorem exclude_off_diagonal (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hG : UnitOperator l L G)
    (hA : 0 ≤ A)
    (hK : L * ((2*A+1) * Fintype.card d) * Fintype.card d < l * (2*K))
    (hc : ContDiffAt ℝ 2 w x) (hw : 0 ≤ G (hessian e w x))
    (hu : Perron.IsSupersolution e G u) (hy : y ∈ ball (0:V) 1)
    (hm : IsLocalMax (fun z : V × V =>
      (w - Perron.quad p A) z.1 - u z.2 - radial K (z.1-z.2)) (x,y)) : x = y := by
  by_contra hne
  have hd := sub_ne_zero.mpr hne
  let f := w - Perron.quad p A
  have hf : ContDiffAt ℝ 2 f x := hc.sub (Perron.quad_smooth _ _).contDiffAt
  obtain ⟨q,hq,hmin,hvar⟩ := moving_endpoint hf (radial_smooth K hd) hm
  have hv := hu y hy q hq hmin
  let I : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let H := Jet.d2 q y - Jet.d2 f x + I
  have hs (v z) : H v z = H z v := by
    change Jet.d2 q y v z - Jet.d2 f x v z + ⟪v,z⟫ =
      Jet.d2 q y z v - Jet.d2 f x z v + ⟪z,v⟫
    unfold Jet.d2
    rw [hq.isSymmSndFDerivAt (by simp) v z,hf.isSymmSndFDerivAt (by simp) v z,
      real_inner_comm]
  have he (v) : H v v = Jet.d2 q y v v - Jet.d2 f x v v + ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  have hp (v) : 0 ≤ H v v := by
    have h := hvar v v
    rw [sub_self,map_zero] at h
    rw [he]
    linarith only [h]
  have hb : 2*K * ‖x-y‖^2 ≤ H (x-y) (x-y) := by
    let v := x-y
    have h := hvar v (-v)
    rw [show -v-v = (-2:ℝ) • v by rw [neg_smul,two_smul];abel] at h
    simp only [map_neg,_root_.neg_apply,neg_neg,map_smul,_root_.smul_apply,smul_eq_mul,norm_neg] at h
    unfold v at h
    rw [radial_d2 K hd] at h
    rw [he]
    linarith only [h]
  have hlow : 2*K ≤ (Fintype.card d : ℝ) * (mat e H).trace := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hd))
    rw [← mul_assoc (‖x-y‖^2) (Fintype.card d : ℝ),mul_comm (‖x-y‖^2) (2*K)]
    exact hb.trans (direction_le_trace e H hs hp _)
  have hmH : hessian e w x + mat e H = hessian e q y + (2*A+1) • 1 := by
    have hh : mat e H = hessian e q y - hessian e f x + 1 := by
      ext i j
      change Jet.d2 q y (e i) (e j) - Jet.d2 f x (e i) (e j) + ⟪e i,e j⟫ =
        Jet.d2 q y (e i) (e j) - Jet.d2 f x (e i) (e j) + (1:Matrix d d ℝ) i j
      rw [orthonormal_iff_ite.mp e.orthonormal,Matrix.one_apply]
    rw [hh,hessian_sub e hc (Perron.quad_smooth _ _).contDiffAt,Perron.quad_hessian,
      add_smul,one_smul]
    abel
  have hupp := (hG.2.2.2 (hessian e q y) _
    (PosSemidef.one.smul (by positivity : 0 ≤ 2*A+1))).2
  have hdown := (hG.2.2.2 (hessian e w x) _ (mat_psd e H hs hp)).1
  rw [hmH] at hdown
  rw [trace_smul,trace_one,smul_eq_mul] at hupp
  have hfin : l * (mat e H).trace ≤ L * ((2*A+1) * Fintype.card d) := by
    linarith only [hupp,hdown,hw,hv]
  linarith only [hK,mul_le_mul_of_nonneg_left hlow hl.le,
    mul_le_mul_of_nonneg_right hfin (Nat.cast_nonneg (α := ℝ) (Fintype.card d))]

end MAKH.ViscInterior
