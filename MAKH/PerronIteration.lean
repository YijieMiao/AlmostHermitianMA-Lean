module

public import MAKH.PerronScale

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

/-- Exact change of polynomial coefficients under spatial and amplitude
rescaling at a nonzero centre, including the constant and linear terms. -/
theorem poly_update (x : V) (c c' : ℝ) (M M' : V →L[ℝ] ℝ)
    (A A' : V →L[ℝ] V →L[ℝ] ℝ) (r b : ℝ) (y : V) :
    Jet.poly x (c+b*c') (M+(b/r) • M') (A+(b/r^2) • A') y =
      Jet.poly x c M A y + b * Jet.poly 0 c' M' A' (r⁻¹ • (y-x)) := by
  simp only [Jet.poly,sub_zero, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

variable [Fintype d] {e : d → V}

/-- A single reduction of the approximation error. The previous polynomial
is a solution of the original equation and the next one is too. -/
theorem flatness_step (hf : Flatness e l L τ ν) (hG : Frozen.UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hin : ball x r ⊆ ball (0:V) 1)
    {c : ℝ} {M : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ} (hsym : ∀ v w, A v w = A w v)
    (he : G (coeff e A) = 0)
    (hbound : ∀ y ∈ ball x r, |u y - Jet.poly x c M A y| ≤ b) :
    ∃ (c' : ℝ) (M' : V →L[ℝ] ℝ) (A' : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A' v w = A' w v) ∧ G (coeff e A') = 0 ∧
      ∀ y ∈ ball x (r*τ), |u y - Jet.poly x c' M' A' y| ≤ b*(τ^ν * τ^2) := by
  let P := Jet.poly x c M A
  have hP : ContDiff ℝ 2 P := by unfold P Jet.poly; fun_prop
  have hq := zoom_solution hc hs ht hP (poly_matrix e x c M A hsym) he hr hb hin hbound
  have ha : 0 < b / r^2 := by positivity
  obtain ⟨d',M',A',hA',he',hsmall⟩ := hf _ (rescale_operator hG (coeff e A) ha) _
    hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  refine ⟨c+b*d', M+(b/r) • M', A+(b/r^2) • A', ?_, ?_, ?_⟩
  · intro v w
    simp only [_root_.add_apply,_root_.smul_apply,hsym v w,hA' v w]
  · change G (coeff e A + (b/r^2) • coeff e A') = 0
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he').resolve_right ha.ne')).trans he
  · intro y hy
    let z := r⁻¹ • (y-x)
    have hz : z ∈ ball (0:V) τ := by
      rw [mem_ball,dist_zero_right]
      unfold z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
      simpa only [mem_ball,dist_eq_norm] using hy
    have h := hsmall z hz
    change |(u (x+r • z) - P (x+r • z))/b - Jet.poly 0 d' M' A' z| ≤ _ at h
    rw [show x+r • z = y by unfold z; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]] at h
    rw [poly_update]
    change |u y - (P y + b * Jet.poly 0 d' M' A' z)| ≤ _
    rw [show u y - (P y + b * Jet.poly 0 d' M' A' z) =
      b * ((u y-P y)/b - Jet.poly 0 d' M' A' z) by field_simp; ring,
      abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left h hb.le

/-- Improvement at one fixed scale implies approximation at every geometric
scale. In particular the assertion does not assume any regularity of u. -/
theorem local_approximants (e : d → V) (hτ : 0 < τ) (ht : τ < 1/4) (_hν : 0 < ν)
    (hf : Flatness e l L τ ν) (hG : Frozen.UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u)
    (htest : IsSupersolution e G u) {s a : ℝ} (hr : 0 < s) (ha : 0 < a)
    (hin : ball x s ⊆ ball (0:V) 1) (hb : ∀ y ∈ ball x s, |u y| ≤ a) (j : ℕ) :
    ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c M A y| ≤ a * (τ^ν)^j * (τ^j)^2 := by
  have aux (i : ℕ) : ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ G (coeff e A) = 0 ∧ ∀ y ∈ ball x (s*τ^i),
        |u y - Jet.poly x c M A y| ≤ a * (τ^ν)^i * (τ^i)^2 := by
    induction i with
    | zero =>
      refine ⟨0,0,0,fun _ _ ↦ rfl,?_,?_⟩
      · exact hG.1
      · simpa [Jet.poly] using hb
    | succ i ih =>
      obtain ⟨c,M,A,hA,hzero,h⟩ := ih
      have hsub : ball x (s*τ^i) ⊆ ball (0:V) 1 :=
        (ball_subset_ball (mul_le_of_le_one_right hr.le
          (pow_le_one₀ hτ.le (by linarith only [ht] : τ ≤ 1)))).trans hin
      have hstep := flatness_step hf hG hc hs htest (by positivity : 0 < s*τ^i)
        (by positivity : 0 < a * (τ^ν)^i * (τ^i)^2) hsub hA hzero h
      rw [pow_succ, pow_succ, ← mul_assoc s,
        show a * ((τ^ν)^i * τ^ν) * (τ^i * τ)^2 =
          a * (τ^ν)^i * (τ^i)^2 * (τ^ν * τ^2) by ring]
      exact hstep
  obtain ⟨c,M,A,hA,_,h⟩ := aux j
  exact ⟨c,M,A,hA,h⟩

end MAKH.Perron
