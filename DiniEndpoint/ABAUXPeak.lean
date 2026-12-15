module
public import DiniEndpoint.ABAUXScale
public import DiniEndpoint.ABAUXPower
public import DiniEndpoint.ABPeak
/-!
# The three functions at a comparison point

The cap is determined by the current weighted maximum and the phase.
The loss at the preceding step appears only in its positive part.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [Nonempty M]
  [NeZero (finrank ℝ E)] {p : ℕ} {u v w : M → ℝ}
  {P K κ A C H L U t μ β ρ Q : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [Nonempty M] [NeZero (finrank ℝ E)] in
theorem phase_pos (hP : 0 < P) (hk : 0 ≤ κ) (A C : ℝ) (v : M → ℝ) (x : M) :
    0 < phase E P κ A C v x := by unfold phase; positivity

theorem cap_upper (hp : 0 < p) (hK : 0 < K)
    (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (x : M) (X : TangentSpace I₀ x) :
    hessian I₀ v x X X ≤ K * cap p (maximum E p K P κ A C v)
      (phase E P κ A C v x) * ‖X‖^2 := by
  by_cases hx : X = 0
  · simp [hx,hessian_def]
  have hn := norm_ne_zero_iff.mpr hx
  let Y := ‖X‖⁻¹ • X
  have hY : ‖Y‖ = 1 := by simp [Y,norm_smul,hx]
  have hu : hessian I₀ v x X X = hessian I₀ v x Y Y * ‖X‖^2 := by
    conv_lhs =>
      rw [show X = ‖X‖ • Y from (smul_inv_smul₀ hn _).symm]
    rw [hessian_def,hessian_def,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  rw [hu]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_comm K,← div_le_iff₀ hK]
  exact cap_majorant hp ((max_attained hv p K P κ A C).2.1 x Y hY)

/-- At an interior peak the penalized cap differs from the normalized
directional Hessian by at most (16HLU + L³)β. -/
theorem peak_for_triple
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I₀ 𝓘(ℝ) ∞ w)
    (hp : 0 < p) (hK : 0 < K) (hP : 0 < P) (hk : 0 ≤ κ)
    (hH : 1 ≤ H) (hL : 0 < L) (ht : 0 < t) (hU : 0 ≤ U)
    (hμ : 0 < μ) (hb : μ ≤ β) (hr : 0 < ρ) (he : K*ρ^2*L^2*β = t*μ)
    (hboundary : U + 4*U*L^2 < L^3) (hsmall : 2*L*U*μ ≤ 1/8)
    (hamp : 8*H ≤ U) (hvar : H*Q ≤ U)
    (hvw : ∀ x, |w x - v x| ≤ U*t*μ)
    (huw : ∀ x, |w x - u x| ≤ U*t*μ/2)
    (hm₀ : maximum E p K P κ A C u ≤ H) (hm : maximum E p K P κ A C v ≤ H)
    (hhigh : 1/4 < maximum E p K P κ A C v)
    (hclose : ∀ x y, dist x y ≤ ρ →
      |phase E P κ A C u y - phase E P κ A C v x| ≤ Q*β ∧
      |phase E P κ A C v y - phase E P κ A C v x| ≤ Q*β ∧
      |phase E P κ A C w y - phase E P κ A C v x| ≤ Q*β) :
    let q := phase E P κ A C v
    let m := maximum E p K P κ A C v
    let d := max (maximum E p K P κ A C u - m) 0
    let c := fun x => cap p m (q x)
    ∃ (x : M) (X z : TangentSpace I₀ x),
      Peak p u v w q c K t μ β ρ L U d m x X z ∧
      c x + L^3*β - hessian I₀ v x X X/K ≤ (16*H*L*U + L^3)*β ∧
      |q x - phase E P κ A C w (riemannianExp I₀ M x z)| ≤ Q*β := by
  intro q m d c
  have hq := phase_continuous hv P κ A C
  have hc : Continuous c := continuous_const.mul hq.neg.rexp
  have hβ := hμ.le.trans hb
  have h₀ := (max_attained hu p K P κ A C).1
  obtain ⟨h₁,hbound,hstart⟩ := max_attained hv p K P κ A C
  have hmid : 1/8 ≤ m := by dsimp [m]; linarith only [h₁]
  have hV (x y : M) (hy : dist x y ≤ ρ) (Y : TangentSpace I₀ y) :
      hessian I₀ v y Y Y ≤ K*(c x+U*β)*‖Y‖^2 := by
    refine (cap_upper (P:=P) (κ:=κ) (A:=A) (C:=C) hp hK hv y Y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) (sq_nonneg _))
    have hv' := cap_gap hp hH hmid hm hm (by linarith only [h₁]) le_rfl (sub_self _).le
      (phase_pos hP hk A C v y).le (phase_pos hP hk A C v x).le (hclose x y hy).2.1
    rw [mul_zero,add_zero,← mul_assoc H Q] at hv'
    exact hv'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hvar hβ))
  have hU' (x y : M) (hy : dist x y ≤ ρ) (Y : TangentSpace I₀ y) :
      hessian I₀ u y Y Y ≤ K*(c x+U*d+U*β)*‖Y‖^2 := by
    refine (cap_upper (P:=P) (κ:=κ) (A:=A) (C:=C) hp hK hu y Y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) (sq_nonneg _))
    have hd : 0 ≤ d := le_max_right _ _
    have hv' := cap_gap hp hH hmid hm₀ hm (by linarith only [h₀]) hd (le_max_left _ _)
      (phase_pos hP hk A C u y).le (phase_pos hP hk A C v x).le (hclose x y hy).1
    rw [← mul_assoc H Q] at hv'
    exact hv'.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hamp hd))
      (mul_le_mul_of_nonneg_right hvar hβ))
  obtain ⟨x,X,z,h⟩ := interior_peak hu hv hw.continuous hq hc hL ht hK hU hμ hb hr he
    hboundary hsmall hhigh (hstart hhigh) hvw huw hV hU'
  refine ⟨x,X,z,h,?_,?_⟩
  · have heq := cap_touch hp hH hm (phase_pos hP hk A C v x).le h.high
      (hbound x X h.unit) (by positivity) h.touch
    have hl := mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*H*(2*L*U) by positivity)
    change cap p m (q x) + L^3*β - _ ≤ _
    change cap p m (q x) - hessian I₀ v x X X / K ≤ _ at heq
    linarith only [hl,heq]
  · rw [abs_sub_comm]
    exact (hclose _ _ ((dist_riemannianExp_le x z).trans h.interior.le)).2.2

end MAKH.AB.Auxiliary
