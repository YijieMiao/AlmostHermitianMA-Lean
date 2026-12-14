module

public import MAKH.ViscInteriorBernstein

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open MAKH.Frozen Matrix Set Metric Filter Topology

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}

/-- Universal semiconcavity for bounded viscosity solutions. No derivative of
the solution or the operator is an input. The centre and shift vary freely. -/
theorem viscosity_second_upper (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ u : V → ℝ, ContinuousOn u (ball 0 1) → Perron.IsSubsolution e G u →
        Perron.IsSupersolution e G u → (∀ x ∈ ball (0:V) 1, |u x| ≤ 1) →
        ∀ x ∈ ball (0:V) (1/8), ∀ h ∈ closedBall (0:V) (1/8),
          u (x+h) + u (x-h) - 2*u x ≤ C * ‖h‖^2 := by
  obtain ⟨M,hm,hlip⟩ := viscosity_lipschitz e hl hL
  let D := 576*L*(Fintype.card d:ℝ)^2
  have hLp := hl.trans_le hL
  have hd : 0 ≤ D := by unfold D;positivity
  let K := 513 + M^2 + D/l
  have hk : 512 < K := by unfold K;linarith only [sq_nonneg M,div_nonneg hd hl.le]
  have hk' : M^2 < K := by unfold K;linarith only [div_nonneg hd hl.le]
  have hk₀ := (sq_nonneg M).trans_lt hk'
  have hK : D < l*K := by
    unfold K
    linarith only [hl,mul_div_cancel₀ D hl.ne',mul_nonneg hl.le (sq_nonneg M)]
  refine ⟨2048*K,by positivity,fun G hG u hc hs ht hb x hx h hh => ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := min 1 (δ/4)
  have he : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨w,hw,hsub,hwl,hwg⟩ := gradient_approx e hl hL hG hs hm (hlip G hG u hc hs ht hb)
    (half_pos he)
  have hx' : x ∈ closedBall (0:V) (1/4) :=
    closedBall_subset_closedBall (by norm_num : (1:ℝ)/8 ≤ 1/4) (ball_subset_closedBall hx)
  have ha := bernstein_bound e hl hG ht hc hb hw hm hwl hwg he (min_le_left _ _) hsub
    hk hk' hK hx' hh
  have hd₀ : (1:ℝ)/32 ≤ depth x := by
    unfold depth
    nlinarith only [mem_ball_zero_iff.mp hx,norm_nonneg x]
  have hr : energy w u ε x h ≤ 1024*K*‖h‖^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ((by norm_num : (0:ℝ) < 1/32).trans_le hd₀))
    exact ha.trans (by
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32) hd₀ 2
      linarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hk₀.le (sq_nonneg ‖h‖))])
  obtain ⟨hp,hn⟩ := shift_in_domain hx' hh
  unfold energy couple at hr
  linarith only [hr,(abs_le.mp (hsub _ hp).2).1,(abs_le.mp (hsub _ hn).2).1,
    sq_nonneg (w (x+h)-w (x-h)),show ε ≤ δ/4 from min_le_right _ _,hδ]

/-- Unit-direction form of the upper second-difference estimate. -/
theorem viscosity_semiconcave (e : OrthonormalBasis d ℝ V) (hl : 0 < l) (hL : l ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ u : V → ℝ, ContinuousOn u (ball 0 1) → Perron.IsSubsolution e G u →
        Perron.IsSupersolution e G u → (∀ x ∈ ball (0:V) 1, |u x| ≤ 1) →
        ∀ x ∈ ball (0:V) (1/8), ∀ v : V, ‖v‖ = 1 → ∀ t : ℝ, |t| ≤ 1/8 →
          u (x+t • v) + u (x-t • v) - 2*u x ≤ K*t^2 := by
  obtain ⟨K,hk,h⟩ := viscosity_second_upper e hl hL
  refine ⟨K,hk,fun G hG u hc hs ht hb x hx v hv t htv => ?_⟩
  have he : ‖t • v‖ = |t| := by rw [norm_smul,Real.norm_eq_abs,hv,mul_one]
  have hm := h G hG u hc hs ht hb x hx (t • v) (mem_closedBall_zero_iff.mpr (he.trans_le htv))
  rwa [he,sq_abs] at hm

end MAKH.ViscInterior
