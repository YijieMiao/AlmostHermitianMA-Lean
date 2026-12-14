module

import MAKH

open MAKH MAKH.Mollify Set

variable {C R : ℝ} {Ω : ℝ → ℝ}

example (r : ℝ) : scaled C Ω r = C * (Ω (C*r) + r) := rfl

example {M : Type*} [PseudoMetricSpace M] {F G : M → ℝ}
    (hC : 1 ≤ C) (hm : IsDataModulus F Ω R)
    (hG : ∀ x y, dist x y ≤ R/C → |G x - G y| ≤ scaled C Ω (dist x y)) :
    IsDataModulus G (scaled C Ω) (R/C) := scaled_modulus hC hm hG

example (hC : 1 ≤ C) (hr : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ r ∈ Icc 0 R, 0 ≤ Ω r) (hi : DiniAt Ω R 1) :
    DiniAt (scaled C Ω) (R/C) 1 := scaled_dini hC hr hm hn hi

example (hC : 1 ≤ C) (hr : 0 < R) (hm : MonotoneOn Ω (Icc 0 R))
    (hn : ∀ r ∈ Icc 0 R, 0 ≤ Ω r) (hi : DiniAt Ω R (1/2)) :
    DiniAt (scaled C Ω) (R/C) (1/2) := scaled_root_dini hC hr hm hn hi

example {α H : ℝ} (hC : 1 ≤ C) (hr : 0 < R) (h1 : R ≤ 1)
    (ha : 0 < α) (ha' : α ≤ 1)
    (hh : ∀ r ∈ Icc 0 R, Ω r ≤ H * r ^ α) :
    ∀ r ∈ Icc 0 (R/C), scaled C Ω r ≤ (C*(H*C^α + 1)) * r ^ α :=
  scaled_holder hC hr h1 ha ha' hh
