module

public import MAKH.FrozenStart
public import MAKH.JetTaylor

@[expose] public section

open Set Metric Filter Topology
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One contraction scale works for the entire iteration. -/
theorem choose_ratio (D : ℝ) {ν : ℝ} (hν : 0 < ν) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/4 ∧ D * τ^ν ≤ 1/2 := by
  have hc : Continuous (fun t : ℝ => D * t^ν) :=
    continuous_const.mul (Real.continuous_rpow_const hν.le)
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), D * t^ν ≤ 1/2 :=
    ((hc.tendsto 0).eventually (ge_mem_nhds (by simp [Real.zero_rpow hν.ne'] :
      D * (0:ℝ)^ν < 1/2))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) (1/4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨τ,hτ,hs⟩ := (hpos.and hsmall).exists
  exact ⟨τ,hτ.1,hτ.2,hs⟩

/-- MA L1867. Actual coefficients of the update at an arbitrary centre. -/
theorem update_formula (p : V) (c b : ℝ) (L M : V →L[ℝ] ℝ)
    (A B : V →L[ℝ] V →L[ℝ] ℝ) {s : ℝ} (hs : 0 < s) (x : V) :
    Jet.poly p (c + s^2*b) (L + s • M) (A+B) x =
      Jet.poly p c L A x + s^2 * Jet.poly 0 b M B (s⁻¹ • (x-p)) := by
  simp only [Jet.poly, sub_zero, map_smul, _root_.smul_apply, _root_.add_apply, smul_eq_mul]
  field_simp
  ring

/-- Convert the normalized Taylor remainder to the exact next-scale error. -/
theorem updated_error (u P Q : V → ℝ) (p : V) {s τ a C μ : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (h : ∀ y ∈ ball (0:V) τ, |(u (p + s • y) - P (p + s • y)) / s^2 - Q y| ≤
      C * μ + (a/2) * τ^2) (x : V) (hx : x ∈ ball p (s*τ)) :
    |u x - (P x + s^2 * Q (s⁻¹ • (x-p)))| ≤ (a/2 + C/τ^2 * μ) * (s*τ)^2 := by
  let y := s⁻¹ • (x-p)
  have hy : y ∈ ball (0:V) τ := by
    rw [mem_ball,dist_zero_right,show y = s⁻¹ • (x-p) from rfl, norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs),inv_mul_lt_iff₀ hs,← dist_eq_norm]
    exact mem_ball.mp hx
  have hxy : p + s • y = x := by unfold y; rw [smul_inv_smul₀ hs.ne',add_sub_cancel]
  have he := h y hy
  rw [hxy] at he
  have h' := mul_le_mul_of_nonneg_left he (sq_nonneg s)
  rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul, abs_of_nonneg (sq_nonneg s),
    mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'), ← sub_add_eq_sub_sub] at h'
  refine h'.trans (le_of_eq ?_)
  field_simp
  ring

/-- MA L1862–1880. A single improvement with the comparison function v.
The inputs on v are exactly the comparison and interior regularity information
used here. The next polynomial, preservation of the frozen equation and
the next two error bounds are consequences. -/
theorem quadratic_step (e : d → V) (F : Matrix d d ℝ → ℝ) (f₀ : ℝ)
    (u v : V → ℝ) (p : V) (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ)
    (hA : ∀ z w, A z w = A w z)
    {s τ a C μ D ν : ℝ} (hs : 0 < s) (ht : 0 < τ) (ha : 0 ≤ a) (hν : 0 < ν)
    (hsmall : D * τ^ν ≤ 1/2)
    (hv : ∀ y ∈ ball (0:V) τ, ContDiffAt ℝ 2 v y)
    (hb : ‖Jet.d2 v 0‖ ≤ D * a)
    (hmod : ∀ y ∈ ball (0:V) τ, ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D * a * ‖y‖^ν) :
    let P := Jet.poly p c L A
    let w := fun y => (u (p + s • y) - P (p + s • y)) / s^2
    (∀ y ∈ ball (0:V) τ, |w y - v y| ≤ C * μ) →
    F (hessian e P p + hessian e v 0) - f₀ = 0 →
    let A' := A + Jet.d2 v 0
    let P' := Jet.poly p (c + s^2*v 0) (L + s • fderiv ℝ v 0) A'
    (∀ z w, A' z w = A' w z) ∧
    (∀ x, Jet.d2 P' x - Jet.d2 P x = Jet.d2 v 0 ∧ F (hessian e P' x) = f₀) ∧
    ‖A' - A‖ ≤ D * a ∧
    (∀ x ∈ ball p (s*τ), |u x - P' x| ≤ (a/2 + C/τ^2 * μ) * (s*τ)^2) := by
  intro P w hcomp he A' P'
  let Q := Jet.poly 0 (v 0) (fderiv ℝ v 0) (Jet.d2 v 0)
  have hsV : ∀ z w, Jet.d2 v 0 z w = Jet.d2 v 0 w z :=
    (hv 0 (mem_ball_self ht)).isSymmSndFDerivAt (by simp)
  have hsA (z w) : A' z w = A' w z := by
    simp only [A',_root_.add_apply, hA z w, hsV z w]
  have hP (x) : Jet.d2 P x = A := Jet.poly_hessian p c L A hA x
  have hP' (x) : Jet.d2 P' x = A' := Jet.poly_hessian _ _ _ _ hsA x
  refine ⟨hsA, ?_, ?_, ?_⟩
  · intro x
    have hmat : hessian e P' x = hessian e P p + hessian e v 0 := by
      ext i j
      change Jet.d2 P' x (e i) (e j) = Jet.d2 P p (e i) (e j) + Jet.d2 v 0 (e i) (e j)
      rw [hP' x,hP p]
      rfl
    rw [hP' x,hP x,hmat,sub_eq_zero.mp he]
    exact ⟨add_sub_cancel_left _ _,rfl⟩
  · rw [show A' - A = Jet.d2 v 0 from add_sub_cancel_left A (Jet.d2 v 0)]
    exact hb
  · have hD : 0 ≤ D * a := (norm_nonneg (Jet.d2 v 0)).trans hb
    have hosc (y) (hy : y ∈ ball (0:V) τ) : ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ a/2 := by
      have hyt : ‖y‖ ≤ τ := by simpa only [dist_zero_right] using (mem_ball.mp hy).le
      refine ((hmod y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hyt hν.le) hD)).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hsmall ha]
    have hQ (y) (hy : y ∈ ball (0:V) τ) : |w y - Q y| ≤ C * μ + (a/2) * τ^2 :=
      (abs_sub_le _ (v y) _).trans (add_le_add (hcomp y hy)
        (Jet.taylor_error ht (div_nonneg ha zero_le_two) hv hosc y hy))
    intro x hx
    unfold P' A'
    rw [update_formula p c (v 0) L (fderiv ℝ v 0) A (Jet.d2 v 0) hs]
    exact updated_error u P Q p hs ht hQ x hx

end MAKH.Frozen
