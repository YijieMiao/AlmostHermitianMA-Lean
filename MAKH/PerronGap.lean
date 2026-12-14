module

public import MAKH.PerronDiagonal

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

namespace Oscillation

variable {δ : ℝ} {f : V → ℝ}


/-- Upper control of the drop between the centred second difference
quotients at two consecutive radii, with no derivative assumptions. -/
def Gap (u : V → ℝ) (τ δ : ℝ) :=
  ∀ z h : V, ‖z‖ ≤ 10*τ → ‖h‖ ≤ 2*τ → 4*diff u z h - diff u z (h+h) ≤ δ

omit [InnerProductSpace ℝ V] in
theorem diff_double (u : V → ℝ) (z h : V) :
    diff u z (h+h) = diff u (z-h) h + 2*diff u z h + diff u (z+h) h := by
  simp only [diff,sub_add_cancel,add_sub_cancel_right,add_assoc,sub_sub]
  ring

omit [InnerProductSpace ℝ V] in
theorem Gap.improve (hu : Gap u τ δ) {D : ℝ} (hD : Diagonal u (2*τ) D) :
    Diagonal u τ (D/8 + 3*δ/2) := by
  intro z h hz hh
  have h0 := norm_nonneg h
  have h1 := norm_add_le z h
  have h2 := norm_add_le (z+h) h
  have h3 := norm_add_le (z+h+h) h
  have hb := hD (z+h) (h+h) (by linarith) (by linarith [norm_add_le h h])
  have ha (x : V) (hx : ‖x+h‖ ≤ 10*τ) :
      4*diff u (x+h) h - (diff u x h + 2*diff u (x+h) h + diff u (x+h+h) h) ≤ δ := by
    simpa only [diff_double u (x+h) h,add_sub_cancel_right] using hu (x+h) h hx hh
  rw [diff_double,diff_double,show z+h+(h+h) = z+h+h+h by abel,add_sub_cancel_right,
    add_sub_cancel_right] at hb
  linarith only [hb,ha z (by linarith),ha (z+h) (by linarith),ha (z+h+h) (by linarith)]

omit [InnerProductSpace ℝ V] in
theorem diagonal_initial (hb : ∀ y ∈ ball (0:V) 1, |u y| ≤ 1) :
    Diagonal u (1/16) 8 := by
  intro z h hz hh
  have hx (y : V) (hy : ‖y‖ < 1) := abs_le.mp (hb y (mem_ball_zero_iff.mpr hy))
  rw [diff,diff,add_sub_cancel_right]
  have h1 := norm_add_le z h
  linarith only [hx z (by linarith),hx (z+h) (by linarith),
    hx (z-h) (by linarith [norm_sub_le z h]),hx (z+h+h) (by linarith [norm_add_le (z+h) h])]

omit [InnerProductSpace ℝ V] in
theorem Gap.iterate (hb : ∀ y ∈ ball (0:V) 1, |u y| ≤ 1)
    {ρ C : ℝ} (hρ : 1/8 < ρ) (hρ' : ρ < 1) (hC : 0 ≤ C)
    (hg : ∀ j : ℕ, Gap u ((1/16)*(1/2)^j) (C*ρ^j)) (j : ℕ) :
    Diagonal u ((1/16)*(1/2)^j) ((8+2*C/(ρ-1/8))*ρ^j) := by
  have hp := sub_pos.mpr hρ
  let D := 8+2*C/(ρ-1/8)
  induction j with
  | zero =>
    simp only [pow_zero,mul_one]
    intro z h hz hh
    exact (diagonal_initial hb z h hz hh).trans (le_add_of_nonneg_right (by positivity))
  | succ i ih =>
    have hr : (0:ℝ) < ρ := by linarith
    have hi : 2*((1/16:ℝ)*(1/2)^(i+1)) = (1/16)*(1/2)^i := by rw [pow_succ]; ring
    have h := (hg (i+1)).improve (by rw [hi]; exact ih)
    intro z y hz hy
    apply (h z y hz hy).trans
    rw [pow_succ]
    change D*ρ^i/8 + 3*(C*(ρ^i*ρ))/2 ≤ D*(ρ^i*ρ)
    have hD : D * (ρ-1/8) = 8*(ρ-1/8)+2*C := by
      unfold D
      rw [add_mul,div_mul_cancel₀ _ hp.ne']
    have hD' : D/8 + 3*(C*ρ)/2 ≤ D*ρ := by
      nlinarith only [hD,hp,hC,mul_nonneg hC (sub_nonneg.mpr hρ'.le)]
    linarith only [mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ ρ^i)]

/-- Separate the decay rates before choosing any particular solution.
The output radius and exponent depend only on the indicated constants. -/
theorem select_scale (n : ℕ) {ρ D : ℝ} (_hρ : 0 < ρ) (hρ' : ρ < 1/4) (hD : 0 < D) :
    ∃ (j : ℕ) (ν : ℝ), 0 < ν ∧
      let t : ℝ := (1/16)*(1/2)^j
      0 < t ∧ t < 1/4 ∧ D*ρ^j ≤ t^ν / 4 * t^2 / factor n / 8 := by
  have hc : Continuous (fun w : ℝ ↦ (1/2:ℝ)^w * (1/2:ℝ)^2) :=
    (Real.continuous_const_rpow (by norm_num)).mul continuous_const
  have h0 : ρ < (1/2:ℝ)^(0:ℝ) * (1/2:ℝ)^2 := by rw [Real.rpow_zero]; linarith
  obtain ⟨ν,hν,hν'⟩ := (continuousAt_const.eventually_lt hc.continuousAt h0).exists_gt
  let A := (1/16:ℝ)^ν / 4 * (1/16:ℝ)^2 / factor n / 8
  let B := (1/2:ℝ)^ν * (1/2:ℝ)^2
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A factor; positivity
  have hratio : ρ/B < 1 := (div_lt_one hB).mpr hν'
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (div_pos hA hD) hratio
  rw [div_pow,div_lt_div_iff₀ (by positivity : 0 < B^j) hD] at hj
  refine ⟨j,ν,hν,by positivity,?_,?_⟩
  · have hle := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j)
    linarith
  · rw [Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2), mul_comm (j:ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
    apply le_trans (b := A * B^j)
    · rw [mul_comm D]; exact hj.le
    · unfold A B
      rw [mul_pow,← pow_mul (1/2:ℝ) 2 j,Nat.mul_comm 2 j]
      exact le_of_eq (by ring)

variable [Fintype d]

/-- Transfer a purely one-sided dyadic fourth-difference bound to the
PDE statements, with constants uniform over operators and solutions. -/
theorem pde_of_gap [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d]
    (e : OrthonormalBasis d ℝ V) (hl : 0 < l) {ρ C : ℝ}
    (hρ : 1/8 < ρ) (hρ' : ρ < 1/4) (hC : 0 ≤ C)
    (hg : ∀ G : Matrix d d ℝ → ℝ, Frozen.UnitOperator l L G →
      ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
      IsSubsolution e G u → IsSupersolution e G u → SmoothApprox e G u →
      (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
      ∀ j : ℕ, Gap u ((1/16)*(1/2)^j) (C*ρ^j)) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν := by
  have hp := sub_pos.mpr hρ
  obtain ⟨j,ν,hν,hτ,ht,hbound⟩ := select_scale (Fintype.card d) (by linarith : 0 < ρ) hρ'
    (by positivity : 0 < 8 + 2*C/(ρ-1/8))
  have hs : SmallDiagonal e l L ((1/16)*(1/2)^j) ν := by
    intro G hG u hc hs ht' ha hb z h hz hh
    have hgap := hg G hG u hc hs ht' ha hb
    exact (Gap.iterate hb hρ (by linarith) hC hgap j z h hz hh).trans hbound
  obtain ⟨D,hD,hdir,hek⟩ := pde_of_diagonal e hl hτ ht hν hs
  exact ⟨D,ν,hD,hν,hdir,hek⟩

end Oscillation

end MAKH.Perron
