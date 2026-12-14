module
import MAKH
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

example {u : ℕ → E → F} {v : E → F} {m : ℕ} (hm : 0 < m)
    (hc : IsCompact K) (hv : Convex ℝ K)
    (hs : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (u i) x)
    (ht : ∀ x ∈ interior K, Tendsto (fun i ↦ u i x) atTop (𝓝 (v x)))
    (hb : ∀ k ≤ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u i) x‖ ≤ C)
    (heq : ∀ σ : ℕ → ℕ, UniformEquicontinuous
      (fun i (x : K) ↦ iteratedFDeriv ℝ m (u (σ i)) x)) :
    ContDiffOn ℝ m v (interior K) :=
  finite_order_limit hm hc hv hs ht hb heq

end MAKH.CTW
