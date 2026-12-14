module

public import MAKH.FrozenChainDerivative

@[expose] public section

open Set Filter Topology Metric
namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Recover both actual Fréchet derivatives from a family of approximating
polynomials without any assumed differentiability of the function. -/
theorem jets_at_scales {W : Set V} {u : V → ℝ} {s a τ ρ : ℝ}
    (ho : IsOpen W) (hs : 0 < s) (ha : 0 < a) (ht : 0 < τ) (ht' : τ < 1)
    (hr : 0 < ρ) (hr' : ρ < 1)
    (hu : ∀ x ∈ W, ∀ y ∈ ball x s, |u y| ≤ a*s^2)
    (h : ∀ x ∈ W, ∀ j : ℕ, ∃ (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c L A y| ≤ a * ρ^j * (s*τ^j)^2) :
    let D := (256/τ^2)/(1-ρ)
    (∀ x ∈ W, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
      ‖Jet.d2 u x‖ ≤ (256+D)*a) ∧
    (∀ x ∈ W, ∀ y ∈ W, ∀ i : ℕ, dist x y ≤ s*τ^i/2 →
      ‖Jet.d2 u x - Jet.d2 u y‖ ≤ 256*((2+2*D)*a*ρ^i)) := by
  intro D
  have hd : 0 ≤ D := div_nonneg (by positivity) (sub_nonneg.mpr hr'.le)
  let C := (2+2*D)*a
  have hc : 0 ≤ C := by unfold C; positivity
  have h₁ (x) (hx : x ∈ W) :
      DifferentiableAt ℝ u x ∧
      ∃ (A : V →L[ℝ] V →L[ℝ] ℝ), (∀ v w, A v w = A w v) ∧ ‖A‖ ≤ (256+D)*a ∧
        ∀ i : ℕ, ∀ y ∈ ball x (s*τ^i),
          |u y - Jet.poly x (u x) (fderiv ℝ u x) A y| ≤ C*ρ^i*(s*τ^i)^2 := by
    obtain ⟨L,A,hA,hb,hj⟩ := point_jet hs ha ht ht' hr hr' (hu x hx) (h x hx)
    have hL := first_from_expansion hs ht ht' hr hr' hc hj
    rw [hL.fderiv]
    exact ⟨hL.differentiableAt,A,hA,hb,hj⟩
  have h₂ (x) (hx : x ∈ W) :
      DifferentiableAt ℝ (fderiv ℝ u) x ∧
      (∀ v w, Jet.d2 u x v w = Jet.d2 u x w v) ∧ ‖Jet.d2 u x‖ ≤ (256+D)*a ∧
      ∀ i : ℕ, ∀ y ∈ ball x (s*τ^i),
        |u y - Jet.poly x (u x) (fderiv ℝ u x) (Jet.d2 u x) y| ≤ C*ρ^i*(s*τ^i)^2 := by
    obtain ⟨_,A,hA,hb,hj⟩ := h₁ x hx
    have hz : Tendsto (fun i : ℕ => 8*(C*ρ^i)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul C).const_mul 8
    have hD : HasFDerivAt (fderiv ℝ u) A x := by
      refine derivative_from_scales hs ht ht' (ho.mem_nhds hx) hz ?_
      intro i y hy hdist
      obtain ⟨_,B,hB,_,hk⟩ := h₁ y hy
      exact (compare_expansions (by positivity) (by positivity) hdist hA hB (hj i) (hk i)).1
    rw [show Jet.d2 u x = A from hD.fderiv]
    exact ⟨hD.differentiableAt,hA,hb,hj⟩
  refine ⟨fun x hx => ⟨(h₁ x hx).1,(h₂ x hx).1,(h₂ x hx).2.2.1⟩,?_⟩
  intro x hx y hy i hi
  obtain ⟨_,hA,_,hj⟩ := h₂ y hy
  obtain ⟨_,hB,_,hk⟩ := h₂ x hx
  exact (compare_expansions (by positivity) (by positivity) hi hA hB (hj i) (hk i)).2

omit [NormedSpace ℝ V] in
/-- From geometric oscillation bounds to the same Hölder exponent. This also
handles pairs farther apart than the first working radius. -/
theorem geometric_holder {Z : Type*} [NormedAddCommGroup Z]
    {W : Set V} {f : V → Z} {s τ ν K : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (ht' : τ < 1) (hν : 0 < ν) (hK : 0 ≤ K)
    (hb : ∀ x ∈ W, ‖f x‖ ≤ K/2)
    (ho : ∀ x ∈ W, ∀ y ∈ W, ∀ i : ℕ, dist x y ≤ s*τ^i/2 →
      ‖f x - f y‖ ≤ K*(τ^ν)^i)
    (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W) :
    ‖f x - f y‖ ≤ K*(2/τ)^ν/s^ν * dist x y ^ ν := by
  by_cases he : x = y
  · simp [he,Real.zero_rpow hν.ne']
  have hdist := dist_pos.mpr he
  have hscale : ∃ i : ℕ, τ/2 * (s*τ^i) ≤ dist x y ∧ ‖f x-f y‖ ≤ K*(τ^ν)^i := by
    rcases le_total (dist x y) (s/2) with h|h
    · obtain ⟨i,_,hi,hi'⟩ := adjacent_radius hs ht ht' hdist 0 (by simpa using h)
      exact ⟨i,hi'.le,ho x hx y hy i hi⟩
    · refine ⟨0,?_,?_⟩
      · rw [pow_zero,mul_one]
        linarith only [h,mul_le_mul_of_nonneg_right ht'.le hs.le]
      · rw [pow_zero,mul_one]
        exact (norm_sub_le _ _).trans (by linarith only [hb x hx,hb y hy])
  obtain ⟨i,hi,hval⟩ := hscale
  have hr : τ^i ≤ 2/τ * dist x y/s := by
    rw [le_div_iff₀ hs,div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [hi]
  have hpow := Real.rpow_le_rpow (by positivity) hr hν.le
  rw [← Real.rpow_natCast_mul ht.le,mul_comm (i:ℝ), Real.rpow_mul_natCast ht.le,
    Real.div_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) hdist.le] at hpow
  exact hval.trans ((mul_le_mul_of_nonneg_left hpow hK).trans_eq (by ring))

theorem twice_of_holder {W : Set V} {u : V → ℝ} {C ν : ℝ} (ho : IsOpen W) (hν : 0 < ν)
    (h₁ : ∀ x ∈ W, DifferentiableAt ℝ u x)
    (h₂ : ∀ x ∈ W, DifferentiableAt ℝ (fderiv ℝ u) x)
    (hh : ∀ x ∈ W, ∀ y ∈ W, ‖Jet.d2 u x - Jet.d2 u y‖ ≤ C * dist x y ^ ν) :
    ∀ x ∈ W, ContDiffAt ℝ 2 u x := by
  have hc : ContinuousOn (Jet.d2 u) W := by
    intro x hx
    have hlim : Tendsto (fun y => C * dist y x ^ ν) (𝓝[W] x) (𝓝 0) := by
      have hg : Continuous (fun y => C * dist y x ^ ν) := by fun_prop
      simpa only [dist_self,Real.zero_rpow hν.ne',mul_zero] using
        (hg.continuousWithinAt (s := W) (x := x)).tendsto
    apply (Metric.continuousWithinAt_iff (f := Jet.d2 u)).mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    refine ⟨δ,hδ,fun y hy hy' => ?_⟩
    rw [dist_eq_norm (Jet.d2 u y) (Jet.d2 u x)]
    have he := h hy hy'
    rw [dist_zero_right,Real.norm_eq_abs] at he
    exact (hh y hy x hx).trans_lt ((le_abs_self _).trans_lt he)
  have hd : ContDiffOn ℝ (0+1) (fderiv ℝ u) W :=
    (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
      ⟨fun x hx => (h₂ x hx).differentiableWithinAt, by simp,contDiffOn_zero.mpr hc⟩
  have hd' : ContDiffOn ℝ (1+1) u W :=
    (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
      ⟨fun x hx => (h₁ x hx).differentiableWithinAt, by simp,by simpa using hd⟩
  intro x hx
  exact hd'.contDiffAt (ho.mem_nhds hx)

end MAKH.Frozen
