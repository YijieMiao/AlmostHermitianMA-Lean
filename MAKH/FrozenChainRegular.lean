module

public import MAKH.FrozenChainScales

@[expose] public section

open Set Filter Topology Metric
namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- From value approximations at all centres and scales to genuine C²
regularity with the same Hölder exponent. The constant is independent of
the open set, the function, the scale and the amplitude. No derivatives or
compatibility between the polynomials enter the assumptions. -/
theorem all_jets {τ ν : ℝ} (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ (W : Set V) (u : V → ℝ) (s a : ℝ),
    IsOpen W → 0 < s → 0 < a →
    (∀ x ∈ W, ∀ y ∈ ball x s, |u y| ≤ a) →
    (∀ x ∈ W, ∀ j : ℕ, ∃ (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c L A y| ≤ a * (τ^ν)^j * (τ^j)^2) →
    (∀ x ∈ W, ContDiffAt ℝ 2 u x ∧ ‖Jet.d2 u x‖ ≤ D * a / s^2) ∧
    (∀ x ∈ W, ∀ y ∈ W, ‖Jet.d2 u x - Jet.d2 u y‖ ≤ D * a / (s^(2+ν)) * dist x y ^ ν) := by
  let ρ := τ^ν
  have ht₁ : τ < 1 := by linarith only [ht]
  have hr : 0 < ρ := Real.rpow_pos_of_pos hτ _
  have hr' : ρ < 1 := Real.rpow_lt_one hτ.le ht₁ hν
  let T := (256/τ^2)/(1-ρ)
  have hT : 0 < T := div_pos (by positivity) (sub_pos.mpr hr')
  let C := 256*(2+2*T)+2*(256+T)
  let D := C+C*(2/τ)^ν
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro W u s a ho hs ha hu hj
  let b := a/s^2
  have hb : 0 < b := by unfold b; positivity
  have hu' (x) (hx : x ∈ W) (y) (hy : y ∈ ball x s) : |u y| ≤ b*s^2 := by
    unfold b
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
    exact hu x hx y hy
  have hj' (x) (hx : x ∈ W) (j : ℕ) :
      ∃ (c : ℝ) (L : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
        (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
          |u y - Jet.poly x c L A y| ≤ b * ρ^j * (s*τ^j)^2 := by
    obtain ⟨c,L,A,hA,hP⟩ := hj x hx j
    refine ⟨c,L,A,hA,fun y hy => (hP y hy).trans_eq ?_⟩
    unfold b ρ
    field_simp
  obtain ⟨hd,hscale⟩ := jets_at_scales ho hs hb hτ ht₁ hr hr' hu' hj'
  have hbound (x) (hx : x ∈ W) : ‖Jet.d2 u x‖ ≤ C*b/2 := by
    refine (hd x hx).2.2.trans ?_
    change (256+T)*b ≤ C*b/2
    unfold C
    linarith only [hb,mul_pos hT hb]
  have hcl (x) (hx : x ∈ W) (y) (hy : y ∈ W) (i : ℕ) (hi : dist x y ≤ s*τ^i/2) :
      ‖Jet.d2 u x - Jet.d2 u y‖ ≤ C*b*(τ^ν)^i := by
    refine (hscale x hx y hy i hi).trans ?_
    change 256*((2+2*T)*b*ρ^i) ≤ C*b*ρ^i
    unfold C
    linarith only [show 0 < (256+T)*b*ρ^i by positivity]
  have hmod (x) (hx : x ∈ W) (y) (hy : y ∈ W) :
      ‖Jet.d2 u x - Jet.d2 u y‖ ≤ D * a / (s^(2+ν)) * dist x y ^ ν := by
    refine (geometric_holder (f := Jet.d2 u) hs hτ ht₁ hν
      (mul_pos hC hb).le hbound hcl x hx y hy).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.rpow_add hs,Real.rpow_two]
    unfold b
    field_simp
    unfold D
    linarith only [hC,ha,mul_pos hC ha]
  have hc := twice_of_holder ho hν (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2.1) hmod
  refine ⟨fun x hx => ⟨hc x hx,(hbound x hx).trans ?_⟩,hmod⟩
  rw [mul_div_assoc D]
  change C*b/2 ≤ D*b
  unfold D
  linarith only [mul_pos hC hb,show 0 < C*(2/τ)^ν*b by positivity]

end MAKH.Frozen
