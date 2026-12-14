module

import MAKH

open MeasureTheory Set
example {K R α : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => Real.sqrt (K * t ^ α) / t) (Ioc 0 R) ∧
      (∫ t in Ioc (0:ℝ) R, Real.sqrt (K * t ^ α) / t) = 2 * Real.sqrt K * R ^ (α/2) / α :=
  MAKH.holder_root_dini hK hR hα
