module

import MAKH

open Set MAKH.Flat
open scoped ContDiff

example (x y : ℝ × ℝ) : wrap (x + y) = wrap x + wrap y := wrap_add x y

example (x y : ℝ × ℝ) : wrap (x - y) = wrap x - wrap y := wrap_sub x y

example (z : Two) : ∃ a : ℝ × ℝ, wrap a = z ∧ ‖a‖ = ‖z‖ := exists_rep z

example (z : Two) : rep2 z = (exists_rep z).choose := rfl

example (z : Two) : wrap (rep2 z) = z := wrap_rep2 z

example (z : Two) : ‖rep2 z‖ = ‖z‖ := norm_rep2 z

example : Function.Surjective wrap := wrap_surjective

example (z : Two) : ‖rep2 z‖ ≤ 1 / 2 := norm_rep2_le z

example {x y : ℝ × ℝ} (he : wrap x = wrap y) (hd : dist x y < 1) : x = y :=
  wrap_injective_of_dist_lt_one he hd

example (x y : Two) :
    ∃ u v : ℝ × ℝ, wrap u = x ∧ wrap v = y ∧ ‖u‖ ≤ 3 / 4 ∧ ‖v‖ ≤ 3 / 4 ∧
      dist u v = dist x y :=
  simultaneous_reps x y

variable {f : ℝ × ℝ → ℝ} {c : ℝ}

example (z : Two) : periodize f z = f (rep2 z) := rfl

example (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c) {x : ℝ × ℝ} (hx : ‖x‖ < 7 / 8) :
    periodize f (wrap x) = f x :=
  periodize_eq hc hx

example (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c) : range (periodize f) = range f :=
  periodize_range hc

example {n : ℕ∞ω} (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (lift2 (periodize f)) :=
  periodize_contDiff hc hf

example (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    (hf : Differentiable ℝ f) {z t : ℝ × ℝ} (he : wrap t = wrap z) (ht : ‖t‖ < 7 / 8) :
    fderiv ℝ (lift2 (periodize f)) z = fderiv ℝ f t :=
  periodize_fderiv hc hf he ht

example (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    {z t : ℝ × ℝ} (he : wrap t = wrap z) (ht : ‖t‖ < 7 / 8) :
    laplacian (fun a b => lift2 (periodize f) (a, b)) z.1 z.2 =
      laplacian (fun a b => f (a, b)) t.1 t.2 :=
  periodize_laplacian hc he ht

example (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c) :
    deriv (deriv (fun t => lift2 (periodize f) (t, 0))) 0 =
      deriv (deriv (fun t => f (t, 0))) 0 :=
  periodize_center_xx hc
