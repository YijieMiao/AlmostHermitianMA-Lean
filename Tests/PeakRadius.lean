module

import MAKH.PeakRadius
import Mathlib.Util.AssertNoSorry

open MAKH.Manuscript Filter Topology Set
open scoped Real

assert_no_sorry MAKH.Manuscript.hessian_radius_window
assert_no_sorry MAKH.Manuscript.peak_radius_small
assert_no_sorry MAKH.Manuscript.uniform_peak_bound

-- The radius controls every admissible positive cost at once.
example {Ω I : ℝ → ℝ} {B ρ₀ : ℝ} (hB : 0 ≤ B) (hρ₀ : 0 < ρ₀)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hI : Tendsto I (𝓝[>] 0) (𝓝 0)) :
    ∃ ρ ∈ Ioc 0 ρ₀, ∀ r : ℝ, 0 < r → r^2 ≤ (1+B)*ρ^2 →
      √(Ω r+r) ≤ 1 ∧ 2/3 ≤ Real.exp (-I r) := by
  obtain ⟨ρ,hρ,hwin⟩ := hessian_radius_window hB hρ₀ hΩ hI
  exact ⟨ρ,hρ,fun _ hr hc => peak_radius_small hB hρ.1.le hwin hr hc⟩

-- Fix the error constant and threshold after choosing ρ. The lower scale
-- is independent of all the solutions indexed by ι, including small peaks.
example {ι : Type*} {Ω I θ : ℝ → ℝ} {B ρ r₀ w C₁ C_R K₀ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hr₀ : 0 < r₀) (hw : 0 < w) (hC : 0 ≤ C_R)
    (hwindow : ∀ t ∈ Ioc 0 (√(1+B)*ρ), Ω t + t ≤ 1 ∧ 2/3 ≤ Real.exp (-I t))
    (hθ : ∀ t ∈ Ioo 0 (r₀/2), 0 < θ t) (ho : (fun t => √(Ω t+t)) =o[𝓝[>] 0] θ) :
    ∃ rbar ∈ Ioo 0 (r₀/2), ∀ K : ι → ℝ,
      (∀ i, K₀ ≤ K i → ∃ m W r p L D : ℝ,
        K i/2 < m ∧ w ≤ W ∧ 0 < r ∧ r^2 ≤ (1+B)*ρ^2 ∧
        p = 2 - θ r ∧ L = m*W*Real.exp (-I r) ∧ 0 < D ∧ D = L*r^2 ∧ D ≤ C₁*r ∧
        (√(Ω r+r) ≤ 1 → D ≤ (p/2+C_R*√(Ω r+r))*D)) →
      ∀ i, K i ≤ max 1 (max K₀ (3*C₁/(w*rbar))) := by
  obtain ⟨rbar,hbar,_,hunif⟩ := uniform_peak_bound (C₁:=C₁) (K₀:=K₀)
    hB hρ.le hr₀ hw hC hwindow hθ ho
  refine ⟨rbar,hbar,fun K hK i => hunif (K i) ?_⟩
  intro hi
  obtain ⟨m,W,r,p,L,D,hm,hW,hr,hcost,hp,hL,hpos,hD,hgrad,havg⟩ := hK i hi
  refine ⟨m,W,r,L,hm,hW,hr,hcost,hL,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hr
    rw [mul_assoc,← sq,← hD]
    exact hgrad
  · intro hε
    have h : 1 ≤ p/2+C_R*√(Ω r+r) :=
      le_of_mul_le_mul_right (by rw [one_mul]; exact havg hε) hpos
    linarith only [h,hp]
