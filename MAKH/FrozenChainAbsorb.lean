module

public import MAKH.FrozenChainUniform

@[expose] public section

open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type*}

/-- Absolute values of the actual covariant Hessian on pairs of unit-ball
vectors in a frame Q. The index can include both a centre and a chart. -/
def hessianValues (u : X → V → ℝ) (p : X → V)
    (Γ : X → V →L[ℝ] V →L[ℝ] V) (Q : X → V →L[ℝ] V) : Set ℝ :=
  { b | ∃ (x : X) (v w : V), ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
    b = |Chart.realHessian (Γ x) (u x) (p x) (Q x v) (Q x w)| }

omit [Fintype d] [DecidableEq d] in
theorem covariant_estimate (u : V → ℝ) (p : V)
    (Γ : V →L[ℝ] V →L[ℝ] V) (Q : V →L[ℝ] V) {K M N : ℝ}
    (hg : ‖fderiv ℝ u p‖ ≤ K) (hQ : ‖Q‖ ≤ M) (hΓ : ‖Γ‖ ≤ N)
    {v w : V} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |Chart.realHessian Γ u p (Q v) (Q w)| ≤ M^2 * (‖Jet.d2 u p‖ + K*N) := by
  have hK := (norm_nonneg _).trans hg
  have hM := (norm_nonneg _).trans hQ
  have hN := (norm_nonneg Γ).trans hΓ
  have hq (z : V) (hz : ‖z‖ ≤ 1) : ‖Q z‖ ≤ M :=
    (Q.le_opNorm z).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hQ)
  have hqv := hq v hv
  have hqw := hq w hw
  have h₂ := (((Jet.d2 u p) (Q v)).le_opNorm (Q w)).trans
    (mul_le_mul (((Jet.d2 u p).le_opNorm (Q v)).trans
      (mul_le_mul_of_nonneg_left hqv (norm_nonneg _))) hqw (norm_nonneg _) (by positivity))
  have hγ := ((Γ (Q v)).le_opNorm (Q w)).trans
    (mul_le_mul ((Γ.le_opNorm (Q v)).trans
      (mul_le_mul hΓ hqv (norm_nonneg _) hN)) hqw (norm_nonneg _) (by positivity))
  have h₁ := ((fderiv ℝ u p).le_opNorm (Γ (Q v) (Q w))).trans
    (mul_le_mul hg hγ (norm_nonneg _) hK)
  rw [Real.norm_eq_abs] at h₂ h₁
  exact (abs_sub _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

/-- MA L1882–1920. Absorption with the actual covariant Hessian in a frame.
The only finiteness input is for this individual solution. The residual may
grow linearly in its unknown Hessian bound. The right hand side after
absorption is independent of that bound. -/
theorem chain_absorb [Nonempty X] (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η) (hD : 0 ≤ D)
    {s τ R B K M N J : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (ht : 0 < τ) (ht' : τ < 1/4) (hν : 0 < ν) (hsmall : D * τ^ν ≤ 1/2)
    (hR : 0 < R) (hJ : 0 ≤ J)
    (habs : 2 * (M^2 * D) * ((2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2 * J) *
      s / (1-τ) ≤ 1/2)
    (Ω : ℝ → ℝ) (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 R))
    (p : X → V) (u : X → V → ℝ) (f₀ : X → ℝ)
    (E : X → Matrix ι ι ℂ) (W : X → Matrix d ι ℂ)
    (Γ : X → V →L[ℝ] V →L[ℝ] V) (Q : X → V →L[ℝ] V)
    (hQ : ∀ x, ‖Q x‖ ≤ M) (hΓ : ∀ x, ‖Γ x‖ ≤ N)
    (hw : ∀ x, (gram (W x)).map Complex.ofReal ∈ window d η)
    (hB : ∀ x, (|f₀ x| + Fintype.card ι * κ⁻¹ * ‖E x - 1‖) /
      (Fintype.card d * (κ * (η/2))) ≤ B)
    (hu : ∀ x, ContinuousOn (u x) (closedBall (p x) s))
    (hdu : ∀ x, ∀ z ∈ ball (p x) s, ContDiffAt ℝ 2 (u x) z)
    (hg : ∀ x, ∀ z ∈ ball (p x) s, ‖fderiv ℝ (u x) z‖ ≤ K)
    (hfin : BddAbove (hessianValues u p Γ Q)) :
    let H := sSup (hessianValues u p Γ Q)
    let C := (2 * Fintype.card d * (κ * (η/2)))⁻¹/τ^2
    (∀ x i, ∀ z ∈ ball (p x) (s*τ^i),
      |op κ (E x) (W x) (hessian e (u x) z) - f₀ x| ≤
        Ω (R*τ^i) + J*(1+H)*(s*τ^i)) →
    H ≤ 2 * (M^2 * (B + D * (2 * ((2*K+B/2)/s) + 2*C *
      (Ω R + (∫ t in Ioc 0 R, Ω t / t) / |Real.log τ| + J*s/(1-τ))) + K*N)) := by
  intro H C hr
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hzero : (0:ℝ) ∈ hessianValues u p Γ Q := by
    refine ⟨x₀,0,0,by simp,by simp,?_⟩
    simp [Chart.realHessian]
  have hH : 0 ≤ H := le_csSup hfin hzero
  have hC : 0 ≤ C := by unfold C; positivity
  have ht1 : τ < 1 := by linarith only [ht']
  let μ := residuals Ω R s τ (J*(1+H))
  obtain ⟨_,hsum,hbound⟩ := residuals_sum hR hs ht ht1
    (show 0 ≤ J*(1+H) by positivity) hm hΩ hi
  apply iteration_absorb hH habs
  apply csSup_le ⟨0,hzero⟩
  rintro _ ⟨x,v,w,hv,hw',rfl⟩
  have hres (i) (z) (hz : z ∈ ball (p x) (s*τ^i)) :
      |op κ (E x) (W x) (hessian e (u x) z) - f₀ x| ≤ μ i := by
    unfold μ residuals
    rw [mul_assoc (J*(1+H))]
    exact hr x i z hz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hub⟩ :=
    hessian_chain_bound e hd hek (E x) hκ h₁ hη (hw x) (u x) (p x) (f₀ x) hs hs₁ ht ht'
      hν hsmall (hB x) (hu x) (hdu x) (hg x) μ hres hD hsum
  refine (covariant_estimate (u x) (p x) (Γ x) (Q x)
    (hg x _ (mem_ball_self hs)) (hQ x) (hΓ x) hv hw').trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hub (K*N)) (sq_nonneg M)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left hbound (mul_nonneg zero_le_two hC)) _) hD) _) _) (sq_nonneg M)).trans ?_
  unfold C
  exact le_of_eq (by ring)

end MAKH.Frozen
