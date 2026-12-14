module

public import MAKH.FrozenStep
public import MAKH.Projection

@[expose] public section

open Matrix Set Metric
open scoped RealInnerProductSpace
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype d]

/-- A local minimum gives an actual positive semidefinite Hessian matrix. -/
theorem minimum_hessian (e : d → V) {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMin f x) :
    (hessian e f x).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    rw [conjTranspose_apply,star_trivial]
    exact hf.isSymmSndFDerivAt (by simp) (e j) (e i)
  · intro a
    have h' (z : V) : 0 ≤ fderiv ℝ (fderiv ℝ f) x z z := by
      simpa [Chart.realHessian] using Chart.realHessian_nonneg 0 hf hm z
    have h := h' (∑ i, a i • e i)
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul] at h
    simp only [dotProduct,mulVec,star_trivial,hessian,Matrix.of_apply,Finset.mul_sum] at h ⊢
    rw [Finset.sum_comm] at h
    simpa only [mul_left_comm, mul_comm,mul_assoc] using h

omit [Fintype d] in
theorem hessian_sub (e : d → V) {u v : V → ℝ} {x : V}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hessian e (u-v) x = hessian e u x - hessian e v x := by
  have h := remainder_hessian (s := 1) one_pos u v x (by simpa) (by simpa)
  simp only [one_smul, one_pow, div_one] at h
  change Jet.d2 (u - v) x = _ at h
  ext i j
  change Jet.d2 (u - v) x (e i) (e j) = _
  rw [h]
  rfl

variable [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]

/-- Classical comparison in the unit ball with a quantitative pointwise barrier.
The interior minimum argument uses a strictly larger coefficient before taking
its limit. Only a lower ellipticity bound is required. -/
theorem compare_upper (e : OrthonormalBasis d ℝ V) (G : Matrix d d ℝ → ℝ)
    (w v : V → ℝ) {l C μ : ℝ} (hl : 0 < l) (hc : 1 ≤ 2 * Fintype.card d * l * C)
    (hμ : 0 ≤ μ)
    (hG : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hw : ContinuousOn w (closedBall 0 1)) (hv : ContinuousOn v (closedBall 0 1))
    (hdw : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 w y)
    (hdv : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → w y ≤ v y)
    (he : ∀ y ∈ ball (0:V) 1, G (hessian e v y) - G (hessian e w y) ≤ μ)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    w x - v x ≤ C * μ * (1 - ‖x‖^2) := by
  have hd : 0 < (Fintype.card d : ℝ) := by positivity
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_right (zero_le_one.trans hc) (by positivity)
  apply le_of_forall_pos_le_add
  intro ε hε
  let D := C * μ + ε
  have hD : 0 < D := by unfold D; positivity
  let A : V →L[ℝ] V →L[ℝ] ℝ := (2*D) • innerSL ℝ
  let b := Jet.poly (0:V) 0 0 A
  have hA (u z) : A u z = A z u := by
    change (2*D) * ⟪u,z⟫ = (2*D) * ⟪z,u⟫
    rw [real_inner_comm]
  have hb' (y : V) : b y = D * ‖y‖^2 := by
    simp only [b,Jet.poly,zero_apply,zero_add,sub_zero]
    change 2 * D * ⟪y,y⟫ / 2 = _
    rw [real_inner_self_eq_norm_sq]
    ring
  have hdb : ContDiff ℝ 2 b := by unfold b Jet.poly; fun_prop
  obtain ⟨y,hy,hmin⟩ := (isCompact_closedBall (0:V) 1).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_one) ((hv.sub hw).sub hdb.continuous.continuousOn)
  have hy' : ‖y‖ ≤ 1 := by simpa only [dist_zero_right] using mem_closedBall.mp hy
  rcases hy'.lt_or_eq with hi|hi
  · have hm : y ∈ ball (0:V) 1 := by simpa using hi
    have hpos := minimum_hessian e ((hdv y hm).sub (hdw y hm) |>.sub hdb.contDiffAt)
      (hmin.isLocalMin (closedBall_mem_nhds_of_mem hm))
    have hH : hessian e b y = (2*D) • 1 := by
      unfold hessian b
      rw [Jet.poly_hessian _ _ _ _ hA]
      ext i j
      change (2*D) * ⟪e i,e j⟫ = (2*D) * ((1 : Matrix d d ℝ) i j)
      rw [orthonormal_iff_ite.mp e.orthonormal,Matrix.one_apply]
    change (hessian e (v-w-b) y).PosSemidef at hpos
    rw [hessian_sub e (u := v-w) ((hdv y hm).sub (hdw y hm)) hdb.contDiffAt,
      hessian_sub e (hdv y hm) (hdw y hm),hH] at hpos
    have ht := hpos.trace_nonneg
    rw [trace_sub,trace_smul,smul_eq_mul,trace_one] at ht
    have hp := hpos.add (PosSemidef.one.smul (show 0 ≤ 2*D by positivity))
    rw [sub_add_cancel] at hp
    have hell := hG (hessian e w y) _ hp
    rw [add_sub_cancel] at hell
    have hbig : μ < l * (2 * D * Fintype.card d) := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_right hc hμ,
        show 0 < l * ε * Fintype.card d by positivity]
    exact ((hbig.trans_le (mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) hl.le)).not_ge
      (hell.trans (he y hm))).elim
  · have hm : (v-w-b) y ≤ (v-w-b) x := hmin hx
    simp only [Pi.sub_apply,hb',hi,one_pow,mul_one] at hm
    unfold D at hm
    linarith only [hb y hi,hm,mul_nonneg hε.le (sq_nonneg ‖x‖)]

/-- MA L1852–1860. Comparison for classical interior solutions with continuous
boundary data. This includes the pointwise factor lost on taking a supremum. -/
theorem compare_solution (e : OrthonormalBasis d ℝ V) (G : Matrix d d ℝ → ℝ)
    (w v : V → ℝ) {l C μ : ℝ} (hl : 0 < l) (hc : 1 ≤ 2 * Fintype.card d * l * C)
    (hG : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (hw : ContinuousOn w (closedBall 0 1)) (hv : ContinuousOn v (closedBall 0 1))
    (hdw : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 w y)
    (hdv : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → w y = v y)
    (hr : ∀ y ∈ ball (0:V) 1, |G (hessian e w y)| ≤ μ)
    (he : ∀ y ∈ ball (0:V) 1, G (hessian e v y) = 0)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |w x - v x| ≤ C * μ * (1 - ‖x‖^2) ∧ |w x - v x| ≤ C * μ := by
  have hμ := (abs_nonneg _).trans (hr 0 (mem_ball_self one_pos))
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_right (zero_le_one.trans hc) (by positivity)
  have ht : |w x - v x| ≤ C * μ * (1 - ‖x‖^2) := by
    apply abs_sub_le_iff.mpr
    constructor
    · refine compare_upper e G w v hl hc hμ hG hw hv hdw hdv (fun y hy => (hb y hy).le) ?_ x hx
      intro y hy
      rw [he y hy, zero_sub]
      exact (neg_le_abs _).trans (hr y hy)
    · refine compare_upper e G v w hl hc hμ hG hv hw hdv hdw (fun y hy => (hb y hy).ge) ?_ x hx
      intro y hy
      rw [he y hy, sub_zero]
      exact (le_abs_self _).trans (hr y hy)
  exact ⟨ht,ht.trans (mul_le_of_le_one_right (mul_nonneg hC hμ) (sub_le_self _ (sq_nonneg _)))⟩

/-- MA L1843–1851. The a = 0 case follows as well by comparing against constants. -/
theorem amplitude (e : OrthonormalBasis d ℝ V) (G : Matrix d d ℝ → ℝ)
    (v : V → ℝ) {l a : ℝ} (hl : 0 < l)
    (hG : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P + N) - G P)
    (h0 : G 0 = 0) (hv : ContinuousOn v (closedBall 0 1))
    (hdv : ∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → |v y| ≤ a)
    (he : ∀ y ∈ ball (0:V) 1, G (hessian e v y) = 0)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |v x| ≤ a ∧ (a = 0 → v x = 0) := by
  let C := (2 * Fintype.card d * l)⁻¹
  have hc : 1 ≤ 2 * Fintype.card d * l * C := (mul_inv_cancel₀ (by positivity)).ge
  have ht (r : ℝ) (y : V) : hessian e (fun _ => r) y = 0 := by
    ext i j
    simp [hessian]
  have h₁ := compare_upper e G v (fun _ => a) hl hc le_rfl hG hv continuousOn_const hdv
    (fun _ _ => contDiffAt_const) (fun y hy => (abs_le.mp (hb y hy)).2)
    (fun y hy => by rw [he y hy,ht,h0,sub_self]) x hx
  have h₂ := compare_upper e G (fun _ => -a) v hl hc le_rfl hG continuousOn_const hv
    (fun _ _ => contDiffAt_const) hdv (fun y hy => (abs_le.mp (hb y hy)).1)
    (fun y hy => by rw [he y hy,ht,h0,sub_self]) x hx
  have ha : |v x| ≤ a := abs_le.mpr (by constructor <;> linarith only [h₁,h₂])
  exact ⟨ha,fun hz => abs_nonpos_iff.mp (ha.trans hz.le)⟩

end MAKH.Frozen
