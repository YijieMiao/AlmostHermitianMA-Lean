module

public import MAKH.ViscInteriorSmooth

@[expose] public section

namespace MAKH.ViscInterior

open MAKH.Frozen Matrix Metric Set Filter Topology

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype d] [DecidableEq d] [Nonempty d] [FiniteDimensional ℝ V]
    {G : Matrix d d ℝ → ℝ} {u v : V → ℝ} {l L : ℝ}

/-- Difference inequality between a viscosity subsolution and a viscosity
supersolution. Neither operand is required to have derivatives. -/
theorem pucci_difference (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hu : Perron.IsSubsolution e G u)
    (hd : ContinuousOn v (ball 0 1)) (hv : Perron.IsSupersolution e G v)
    {x : V} (hx : x ∈ ball (0:V) 1) {q : V → ℝ} (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMax (u-v-q) x) : PucciUpper l L (hessian e q x) :=
  Frozen.pucci_difference e hl hG hx hd hv (isOpen_ball.mem_nhds hx)
    (smooth_approx e hl hL hG hc hu) hq hm

/-- The two viscosity inequalities for first increments. -/
theorem pucci_first_difference (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hu : ContinuousOn u (ball 0 1))
    (ht : Perron.IsSupersolution e G u) (ha : Perron.IsSubsolution e G u)
    (h : V) {x : V} (hx : x ∈ ball (0:V) 1)
    (hplus : x+h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x) :
    (IsLocalMax ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (hessian e q x)) ∧
    (IsLocalMin ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (-hessian e q x)) :=
  Frozen.pucci_first_difference e hl hG hu ht (smooth_approx e hl hL hG hu ha) h hx hplus q hq

/-- Scaled centred second increments of viscosity solutions satisfy the
upper extremal inequality at each contact. -/
theorem pucci_second_difference (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hu : ContinuousOn u (ball 0 1))
    (ht : Perron.IsSupersolution e G u) (ha : Perron.IsSubsolution e G u)
    (h : V) {a : ℝ} (hpos : 0 < a) {x : V} (hx : x ∈ ball (0:V) 1)
    (hplus : x+h ∈ ball (0:V) 1) (hminus : x-h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMax ((fun y => a*(u (y+h) + u (y-h) - 2*u y)) - q) x) :
    PucciUpper l L (hessian e q x) :=
  Frozen.pucci_second_difference e hl hG hu ht (smooth_approx e hl hL hG hu ha)
    h hpos hx hplus hminus q hq hm

/-- Viscosity comparison with an arbitrary boundary offset. -/
theorem comparison (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hc : ContinuousOn u (closedBall 0 1)) (hu : Perron.IsSubsolution e G u)
    (hd : ContinuousOn v (closedBall 0 1)) (hv : Perron.IsSupersolution e G v)
    {b : ℝ} (hb : ∀ y, ‖y‖ = 1 → u y - v y ≤ b) :
    ∀ x ∈ closedBall (0:V) 1, u x - v x ≤ b := by
  intro x hx
  apply le_of_forall_pos_le_add
  intro ε hε
  let q := Perron.quad (0:V) (-ε)
  have hq := Perron.quad_smooth (0:V) (-ε)
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall (0:V) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) ((hc.sub hd).sub hq.continuous.continuousOn)
  rcases (mem_closedBall_zero_iff.mp hy).lt_or_eq with hi|hi
  · have hiy : y ∈ ball (0:V) 1 := mem_ball_zero_iff.mpr hi
    have h := pucci_difference e hl hL hG (hc.mono ball_subset_closedBall) hu
      (hd.mono ball_subset_closedBall) hv hiy hq.contDiffAt
      (hm.isLocalMax (closedBall_mem_nhds_of_mem hiy))
    have hneg := h 0 ((2*ε) • 1) PosSemidef.zero
      (PosSemidef.one.smul (by positivity : 0 ≤ 2*ε))
      (by rw [Perron.quad_hessian,mul_neg,neg_smul,zero_sub])
    rw [trace_zero,mul_zero,trace_smul,trace_one,smul_eq_mul,zero_sub,neg_nonneg] at hneg
    exact False.elim (hneg.not_gt (by positivity))
  · have hxy : u x - v x - q x ≤ u y - v y - q y := hm hx
    simp only [q,Perron.quad,sub_zero,hi,one_pow,mul_one] at hxy
    linarith only [hxy,hb y hi,mul_nonneg hε.le (sq_nonneg ‖x‖)]

/-- Stability in the maximum norm, including uniqueness for identical data. -/
theorem stability (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hc : ContinuousOn u (closedBall 0 1))
    (hu : Perron.IsSubsolution e G u) (hu' : Perron.IsSupersolution e G u)
    (hd : ContinuousOn v (closedBall 0 1))
    (hv : Perron.IsSubsolution e G v) (hv' : Perron.IsSupersolution e G v)
    {b : ℝ} (hb : ∀ y, ‖y‖ = 1 → |u y - v y| ≤ b) :
    ∀ x ∈ closedBall (0:V) 1, |u x - v x| ≤ b := by
  intro x hx
  rw [abs_sub_le_iff]
  exact ⟨comparison e hl hL hG hc hu hd hv' (fun y hy => (abs_sub_le_iff.mp (hb y hy)).1) x hx,
    comparison e hl hL hG hd hv hc hu' (fun y hy => (abs_sub_le_iff.mp (hb y hy)).2) x hx⟩

end MAKH.ViscInterior
