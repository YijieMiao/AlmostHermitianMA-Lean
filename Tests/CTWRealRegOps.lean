module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

example (hf : Reg α U k f) (ho : IsOpen U) (L : Z →L[ℝ] W) :
    Reg α U k (fun x => L (f x)) :=
  Reg.clm hf ho L

example {g : V → Z} (hf : Reg α U k f) (hg : Reg α U k g) (ho : IsOpen U) :
    Reg α U k (fun x => f x + g x) :=
  Reg.add hf hg ho

example {g : V → W} (hf : Reg α U k f) (hg : Reg α U k g) (ho : IsOpen U) :
    Reg α U k (fun x => (f x, g x)) :=
  Reg.pair hf hg ho

example {ι : Type} (s : Finset ι) {g : ι → V → Z} (ha : α ≤ 1) (ho : IsOpen U)
    (h : ∀ i, Reg α U k (g i)) : Reg α U k (fun x => ∑ i ∈ s, g i x) :=
  reg_sum s ha ho h

example [FiniteDimensional ℝ V] {g : V → V →L[ℝ] ℝ}
    (ha : α ≤ 1) (ho : IsOpen U) (h : ∀ v : V, Reg α U k (fun x => g x v)) :
    Reg α U k g :=
  reg_assemble ha ho h

end MAKH.Boot
