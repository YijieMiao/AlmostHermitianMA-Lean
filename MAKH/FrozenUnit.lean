module

public import MAKH.FrozenCompare

@[expose] public section

open Matrix Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace MAKH.Frozen

variable {V d ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Extend the previous approximation on the open ball to its boundary by
continuity, then divide by the square of the radius. -/
theorem boundary_amplitude {s a : ℝ} (hs : 0 < s) (u P : V → ℝ) (p : V)
    (hu : ContinuousOn u (closedBall p s)) (hp : ContinuousOn P (closedBall p s))
    (ha : ∀ z ∈ ball p s, |u z - P z| ≤ a*s^2) (y : V) (hy : ‖y‖ ≤ 1) :
    |(u (p + s • y) - P (p + s • y)) / s^2| ≤ a := by
  have H : IsClosed {x | x ∈ closedBall p s ∧ |u x - P x| ≤ a*s^2} :=
    isClosed_closedBall.isClosed_le (hu.sub hp).abs continuousOn_const
  have hsub : closure (ball p s) ⊆ {x | x ∈ closedBall p s ∧ |u x - P x| ≤ a*s^2} :=
    closure_minimal (fun x hx => ⟨ball_subset_closedBall hx,ha x hx⟩) H
  have hz : p + s • y ∈ closure (ball p s) := by
    rw [closure_ball p hs.ne',mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hy
  rw [abs_div,abs_of_pos (sq_pos_of_pos hs),div_le_iff₀ (sq_pos_of_pos hs)]
  exact (hsub hz).2

/-- If v vanishes on the closed ball then its Hessian vanishes in the interior.
Only the local equality of the functions is needed. -/
theorem zero_hessian {v : V → ℝ} (hv : ∀ y ∈ closedBall (0:V) 1, v y = 0)
    {x : V} (hx : x ∈ ball (0:V) 1) : Jet.d2 v x = 0 := by
  have h : v =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
    exact hv y hy
  unfold Jet.d2
  rw [h.fderiv.fderiv_eq (𝕜 := ℝ)]
  simp

section
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype ι] [DecidableEq ι]

/-- MA L1815, L1830–1851. The open approximation and one Dirichlet solution
give the unit-amplitude problem with unchanged ellipticity for a > 0.
For a = 0 the solution and the entire interior Hessian are zero. -/
theorem unit_problem (e : OrthonormalBasis d ℝ Y) (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    {κ η : ℝ} (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (p : Y) (u P v : Y → ℝ) {s a : ℝ} (hs : 0 < s)
    (hu : ContinuousOn u (closedBall p s)) (hp : ContinuousOn P (closedBall p s))
    (ha : ∀ z ∈ ball p s, |u z - P z| ≤ a*s^2)
    (hv : ContinuousOn v (closedBall 0 1)) (hdv : ∀ y ∈ ball (0:Y) 1, ContDiffAt ℝ 2 v y)
    (hb : ∀ y, ‖y‖ = 1 → (u (p + s • y) - P (p + s • y)) / s^2 = v y) :
    let F := op κ E W
    let H := hessian e P p
    (∀ y ∈ ball (0:Y) 1, F (H + hessian e v y) = F H) →
    (∀ y ∈ closedBall (0:Y) 1, |v y| ≤ a) ∧
    (a = 0 → (∀ y ∈ closedBall (0:Y) 1, v y = 0) ∧
      (∀ y ∈ ball (0:Y) 1, Jet.d2 v y = 0)) ∧
    (0 < a →
      let v' := a⁻¹ • v
      let G := fun N => (F (H + a • N) - F H) / a
      (∀ y ∈ closedBall (0:Y) 1, |v' y| ≤ 1) ∧
      (∀ y ∈ ball (0:Y) 1, ContDiffAt ℝ 2 v' y ∧ G (hessian e v' y) = 0) ∧
      G 0 = 0 ∧ Continuous G ∧ ConcaveOn ℝ univ G ∧
      ∀ Q N : Matrix d d ℝ, N.PosSemidef →
        κ * (η / 2) * N.trace ≤ G (Q + N) - G Q ∧
        G (Q + N) - G Q ≤ κ⁻¹ * (η⁻¹ / 2) * N.trace) := by
  intro F H he
  let G₀ := fun N => F (H + N) - F H
  have hG (Q N : Matrix d d ℝ) (hn : N.PosSemidef) :
      κ * (η/2) * N.trace ≤ G₀ (Q + N) - G₀ Q := by
    unfold G₀
    rw [sub_sub_sub_cancel_right,← add_assoc]
    exact (op_elliptic hκ h₁ E hw _ hn).1
  have hb' (y) (hy : ‖y‖ = 1) : |v y| ≤ a := by
    rw [← hb y hy]
    exact boundary_amplitude hs u P p hu hp ha y hy.le
  have h := amplitude e G₀ v (by positivity) hG (by simp [G₀]) hv hdv hb'
    (fun y hy => sub_eq_zero.mpr (he y hy))
  refine ⟨fun y hy => (h y hy).1,?_,?_⟩
  · intro hz
    have ht (y) (hy : y ∈ closedBall (0:Y) 1) := (h y hy).2 hz
    exact ⟨ht,fun _ hy => zero_hessian ht hy⟩
  · intro hpos v' G
    refine ⟨?_,?_,normalized_operator hκ h₁ E hw H hpos⟩
    · intro y hy
      rw [show v' y = a⁻¹ * v y from rfl, abs_mul,abs_of_pos (inv_pos.mpr hpos),
        inv_mul_le_iff₀ hpos,mul_one]
      exact (h y hy).1
    · intro y hy
      exact ⟨(hdv y hy).const_smul a⁻¹,
        (normalized_hessian_equation e F H v y hpos).mpr (he y hy)⟩

end

end MAKH.Frozen
