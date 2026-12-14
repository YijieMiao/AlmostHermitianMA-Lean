module

import MAKH

open MAKH MAKH.Flat Set
open scoped Manifold ContDiff

variable {n : ℕ} {u : Torus n → ℝ}

example (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) 2 u) (x : Cover n) :
    2 * (trace (omega u (project x)) - n) =
      (∑ k : Fin n × Bool, Hess (u ∘ project) x (axis k) (axis k)) / 2 :=
  trace_laplacian (c2_cover hu) x

-- Exact endpoint for all dimensions in the manuscript.
example (_hn : 2 ≤ n) (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ u)
    (ht : ∀ p, trace (omega u p) ≤ n) :
    ∃ c : ℝ, ∀ p, u p = c :=
  ⟨u 0, fun p ↦ trace_endpoint (hu.of_le (by simp)) ht p 0⟩
