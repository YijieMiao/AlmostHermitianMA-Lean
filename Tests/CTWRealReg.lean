module
import MAKH
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

omit [InnerProductSpace ℝ V] in
example (h : LocalHolder α U f) (L : Z →L[ℝ] W) :
    LocalHolder α U (fun x => L (f x)) :=
  LocalHolder.clm h L

omit [InnerProductSpace ℝ V] [NormedSpace ℝ Z] in
example {g : V → Z} (hf : LocalHolder α U f) (hg : LocalHolder α U g) :
    LocalHolder α U (fun x => f x + g x) :=
  LocalHolder.add hf hg

example (ha : α ≤ 1) (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    LocalHolder α U f :=
  LocalHolder.of_one ha ho hf

example (α : ℝ≥0) (U : Set V) (k : ℕ) {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (f : V → Z) : Prop :=
  Reg α U k f

example : Reg α U (k+1) f ↔ DifferentiableOn ℝ f U ∧ Reg α U k (fderiv ℝ f) :=
  reg_succ

example : Reg α U 0 f ↔ ContDiffOn ℝ 0 f U ∧ LocalHolder α U f :=
  reg_zero

example (hf : Reg α U k f) (ho : IsOpen U) : ContDiffOn ℝ k f U :=
  Reg.cd hf ho

example (ha : α ≤ 1) (ho : IsOpen U) (hf : ContDiffOn ℝ (k+1) f U) :
    Reg α U k f :=
  reg_of_cd ha ho hf

example (hf : Reg α U (k+1) f) (ha : α ≤ 1) (ho : IsOpen U) :
    Reg α U k f :=
  Reg.lower hf ha ho

example {g : V → Z} (hf : Reg α U k f) (ho : IsOpen U) (h : EqOn g f U) :
    Reg α U k g :=
  Reg.congr hf ho h

end MAKH.Boot
