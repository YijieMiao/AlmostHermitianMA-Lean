module

public import MAKH.PerronBase

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l : ℝ}

variable [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {e : OrthonormalBasis d ℝ V}

/-- Comparison with a smooth supersolution, including a nonzero error
in the classical equation. Only one of the two functions is differentiated. -/
theorem compare_smooth (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hc : ContinuousOn u (closedBall 0 1)) (hu : IsSubsolution e G u)
    (hv : ContinuousOn v (closedBall 0 1))
    (hdv : ∀ z ∈ ball (0:V) 1, ContDiffAt ℝ 2 v z)
    {D : ℝ} (hD : 0 ≤ D)
    (hG : ∀ z ∈ ball (0:V) 1, G (hessian e v z) ≤ 2 * D * l * Fintype.card d)
    (hb : ∀ y, ‖y‖ = 1 → u y ≤ v y)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    u x - v x ≤ D * (1-‖x‖^2) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := D + ε
  let q := v - quad 0 a
  have hq : ContinuousOn q (closedBall 0 1) :=
    hv.sub (quad_smooth _ _).continuous.continuousOn
  obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0:V) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) (hc.sub hq)
  have hy' : ‖y‖ ≤ 1 := by simpa using hy
  rcases hy'.lt_or_eq with hi | hi
  · have hiy : y ∈ ball (0:V) 1 := by simpa using hi
    have hs := hu y hiy q ((hdv y hiy).sub (quad_smooth _ _).contDiffAt)
      (hm.isLocalMax (closedBall_mem_nhds_of_mem hiy))
    have hpos : 0 < a := add_pos_of_nonneg_of_pos hD hε
    have hp : ((2*a) • (1 : Matrix d d ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (by positivity : 0 ≤ 2*a)
    have h := hell (hessian e q y) _ hp
    unfold q at hs h
    rw [hessian_sub e (hdv y hiy) (quad_smooth 0 a).contDiffAt,
      quad_hessian, sub_add_cancel, trace_smul, trace_one, smul_eq_mul] at h
    rw [hessian_sub e (hdv y hiy) (quad_smooth 0 a).contDiffAt, quad_hessian] at hs
    have hcard : 0 < (Fintype.card d : ℝ) := by positivity
    unfold a at h hs
    linarith only [hG y hiy, h, hs, mul_pos (mul_pos hε hl) hcard]
  · have hm' : u x - q x ≤ u y - q y := hm hx
    simp only [q, Pi.sub_apply, quad, sub_zero, hi, one_pow, mul_one, a] at hm'
    linarith only [hm', hb y hi, mul_nonneg hε.le (sq_nonneg ‖x‖)]

theorem compare_classical (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hc : ContinuousOn u (closedBall 0 1)) (hu : IsSubsolution e G u)
    (hv : ContinuousOn v (closedBall 0 1))
    (hdv : ∀ z ∈ ball (0:V) 1, ContDiffAt ℝ 2 v z)
    (hG : ∀ z ∈ ball (0:V) 1, G (hessian e v z) ≤ 0)
    (hb : ∀ y, ‖y‖ = 1 → u y ≤ v y)
    (x : V) (hx : x ∈ closedBall (0:V) 1) : u x ≤ v x := by
  have h := compare_smooth e hl hell hc hu hv hdv (D := 0) le_rfl
    (fun z hz ↦ by simpa using hG z hz) hb x hx
  simpa only [zero_mul, sub_nonpos] using h

section Negate

omit [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d] in
theorem hessian_neg (e : d → V) (q : V → ℝ) (x : V) :
    hessian e (-q) x = -hessian e q x := by
  have h : fderiv ℝ (-q) = -fderiv ℝ q := funext fun _ ↦ fderiv_neg
  rw [hessian, h, fderiv_neg]
  rfl

omit [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d] in
theorem IsSupersolution.neg {e : d → V} (hu : IsSupersolution e G u) :
    IsSubsolution e (fun P ↦ -G (-P)) (-u) := by
  intro z hz q hq hmax
  have hm : IsLocalMin (u - -q) z := by
    filter_upwards [hmax] with y hy
    change -u y - q y ≤ -u z - q z at hy
    change u z - -q z ≤ u y - -q y
    linarith only [hy]
  change 0 ≤ -G (-hessian e q z)
  rw [← hessian_neg]
  exact neg_nonneg.mpr (hu z hz (-q) hq.neg hm)

omit [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d] in
theorem dual_elliptic
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P) :
    ∀ P N : Matrix d d ℝ, N.PosSemidef →
      l * N.trace ≤ (fun H ↦ -G (-H)) (P+N) - (fun H ↦ -G (-H)) P := by
  intro P N hN
  have h := hell (-(P+N)) N hN
  rw [show -(P+N)+N = -P by abel] at h
  linarith only [h]

end Negate

/-- The comparison error used for w in MA §4.1. The exact solution v
need only be a continuous viscosity solution. -/
theorem compare_residual (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hv : ContinuousOn v (closedBall 0 1)) (hs : IsSubsolution e G v)
    (ht : IsSupersolution e G v)
    (hu : ContinuousOn u (closedBall 0 1)) (hdu : ∀ z ∈ ball (0:V) 1, ContDiffAt ℝ 2 u z)
    (hb : ∀ y, ‖y‖ = 1 → u y = v y)
    {C μ : ℝ} (hc : 1 ≤ 2 * Fintype.card d * l * C)
    (hr : ∀ z ∈ ball (0:V) 1, |G (hessian e u z)| ≤ μ)
    (x : V) (hx : x ∈ closedBall (0:V) 1) :
    |u x - v x| ≤ C*μ*(1-‖x‖^2) ∧ |u x - v x| ≤ C*μ := by
  have hμ := (abs_nonneg _).trans (hr 0 (mem_ball_self one_pos))
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_right (zero_le_one.trans hc) (by positivity)
  have hbound : μ ≤ 2*(C*μ)*l*Fintype.card d := by
    linarith only [mul_le_mul_of_nonneg_right hc hμ]
  have h₁ := compare_smooth e hl hell hv hs hu hdu (mul_nonneg hC hμ)
    (fun z hz ↦ ((le_abs_self _).trans (hr z hz)).trans hbound)
    (fun z hz ↦ (hb z hz).ge) x hx
  have h₂ := compare_smooth e hl (dual_elliptic hell) hv.neg ht.neg hu.neg
    (fun z hz ↦ (hdu z hz).neg) (mul_nonneg hC hμ) (fun z hz ↦ by
      rw [hessian_neg, neg_neg]
      exact ((neg_le_abs _).trans (hr z hz)).trans hbound)
    (fun z hz ↦ neg_le_neg (hb z hz).le) x hx
  have h : |u x - v x| ≤ C*μ*(1-‖x‖^2) :=
    abs_sub_le_iff.mpr ⟨by simpa only [Pi.neg_apply, neg_sub_neg] using h₂, h₁⟩
  exact ⟨h, h.trans (mul_le_of_le_one_right (mul_nonneg hC hμ)
    (sub_le_self _ (sq_nonneg _)))⟩

omit [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d] in
theorem hessian_affine (e : d → V) (L : V →L[ℝ] ℝ) (c : ℝ) (x : V) :
    hessian e (fun z ↦ c + L z) x = 0 := by
  have h : fderiv ℝ (fun z ↦ c + L z) = fun _ ↦ L :=
    funext fun _ ↦ (L.hasFDerivAt.const_add c).fderiv
  ext i j
  simp [hessian, h]

/-- Maximum principle for any continuous subsolution. -/
theorem maximum (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hz : G 0 = 0)
    (hc : ContinuousOn u (closedBall 0 1)) (hu : IsSubsolution e G u)
    {a : ℝ} (hb : ∀ y, ‖y‖ = 1 → u y ≤ a)
    (x : V) (hx : x ∈ closedBall (0:V) 1) : u x ≤ a := by
  exact compare_classical e hl hell hc hu (v := fun _ ↦ a) continuousOn_const
    (fun _ _ ↦ contDiffAt_const) (fun z _ ↦ by
      have hh : hessian e (fun _ ↦ a) z = 0 := by ext; simp [hessian]
      rw [hh,hz]) hb x hx

theorem amplitude (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hell : ∀ P N : Matrix d d ℝ, N.PosSemidef → l * N.trace ≤ G (P+N) - G P)
    (hz : G 0 = 0)
    (hc : ContinuousOn u (closedBall 0 1)) (hu : IsSubsolution e G u)
    (hv : IsSupersolution e G u) {a : ℝ} (hb : ∀ y, ‖y‖ = 1 → |u y| ≤ a)
    (x : V) (hx : x ∈ closedBall (0:V) 1) : |u x| ≤ a := by
  exact abs_le'.mpr ⟨maximum e hl hell hz hc hu
    (fun y hy ↦ (le_abs_self _).trans (hb y hy)) x hx,
    maximum e hl (dual_elliptic hell) (by simp [hz]) hc.neg hv.neg
      (fun y hy ↦ (neg_le_abs _).trans (hb y hy)) x hx⟩

end MAKH.Perron
