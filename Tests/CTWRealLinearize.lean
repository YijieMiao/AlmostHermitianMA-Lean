module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

example (F : Z × W → ℝ) (q : ((Z × W) × Z) × W) : ℝ :=
  prolong F q

example {F : Z × W → ℝ} {q : ((Z × W) × Z) × W}
    (h : ContDiffAt ℝ ∞ F q.1.1) : ContDiffAt ℝ ∞ (prolong F) q :=
  prolong_cd h

example {F : Z × W → ℝ} {q : ((Z × W) × Z) × W}
    (h : ContDiffAt ℝ ∞ F q.1.1) (b : W) :
    D (prolong F) q (0,b) = D F q.1.1 (0,b) :=
  prolong_D h b

example {F : Data V Z → ℝ} {q : Data V (Data V Z × Z)}
    (h : ContDiffAt ℝ ∞ F q.1.1) (he : Elliptic F q.1.1) :
    Elliptic (prolong F) q :=
  prolong_elliptic h he

example {x : V} (h : ContDiffAt ℝ 2 f x) (v : V) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x = fderiv ℝ (fderiv ℝ f) x v :=
  swap h v

example (z : V → Z) (u : V → ℝ) (v x : V) : Data V Z × Z :=
  params z u v x

example {x : V} {F : Z → ℝ} {g : V →L[ℝ] Z}
    (hf : HasFDerivAt f g x) (h : ContDiffAt ℝ ∞ F (f x))
    (hn : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] F ∘ f) (v : V) :
    D F (f x) (g v) = 0 :=
  parameter_chain hf h hn v

example {F : Data V Z → ℝ} {z : V → Z} {u : V → ℝ}
    (ho : IsOpen U) (hz : DifferentiableOn ℝ z U) (hu : ContDiffOn ℝ 3 u U)
    (hzero : ∀ x ∈ U, F (state z u x) = 0) (v x : V) (hx : x ∈ U)
    (h : ContDiffAt ℝ ∞ F (state z u x)) :
    prolong F (state (params z u v) (fun y => fderiv ℝ u y v) x) = 0 :=
  prolong_eq ho hz hu hzero v x hx h

end MAKH.Boot
