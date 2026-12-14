module

import MAKH

open Set MeasureTheory
example {R : ℝ} {Ω : ℝ → ℝ} (h : 0 < R) (hm : MonotoneOn Ω (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hi : IntegrableOn (fun t => √(Ω t) / t) (Ioc 0 R)) :
    IntegrableOn (fun t => Ω t / t) (Ioc 0 R) ∧
    IntegrableOn (fun t => (Ω t + √t) / t) (Ioc 0 R) ∧
    IntegrableOn (fun t => √(Ω t + t) / t) (Ioc 0 R) := by
  have h₂ := MAKH.dini_half.mpr hi
  have h₁ := MAKH.dini_half_implies_one h hm hn h₂
  have hh := MAKH.scale_inputs h hm hn
  exact ⟨MAKH.dini_one.mp h₁, (hh.1 h₁).2.2, (hh.2 h₂).2.2⟩
