module

public import MAKH.CTWRealReg

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

theorem Reg.clm (hf : Reg α U k f) (ho : IsOpen U) (L : Z →L[ℝ] W) :
    Reg α U k (fun x => L (f x)) := by
  induction k generalizing Z W with
  | zero =>
    exact reg_zero.mpr ⟨L.contDiff.comp_contDiffOn (reg_zero.mp hf).1,
      (reg_zero.mp hf).2.clm L⟩
  | succ k ih =>
    obtain ⟨hd, hd'⟩ := reg_succ.mp hf
    refine reg_succ.mpr ⟨L.differentiable.comp_differentiableOn hd,
      (ih hd' (ContinuousLinearMap.compL ℝ V Z W L)).congr ho ?_⟩
    intro x hx
    exact (L.hasFDerivAt.comp x (hd.differentiableAt (ho.mem_nhds hx)).hasFDerivAt).fderiv

theorem Reg.add {g : V → Z} (hf : Reg α U k f) (hg : Reg α U k g) (ho : IsOpen U) :
    Reg α U k (fun x => f x + g x) := by
  induction k generalizing Z with
  | zero =>
    exact reg_zero.mpr ⟨(reg_zero.mp hf).1.add (reg_zero.mp hg).1,
      (reg_zero.mp hf).2.add (reg_zero.mp hg).2⟩
  | succ k ih =>
    obtain ⟨hd, hd'⟩ := reg_succ.mp hf
    obtain ⟨he, he'⟩ := reg_succ.mp hg
    refine reg_succ.mpr ⟨hd.add he, (ih hd' he').congr ho ?_⟩
    intro x hx
    exact ((hd.differentiableAt (ho.mem_nhds hx)).hasFDerivAt.add
      (he.differentiableAt (ho.mem_nhds hx)).hasFDerivAt).fderiv

theorem Reg.pair {g : V → W} (hf : Reg α U k f) (hg : Reg α U k g) (ho : IsOpen U) :
    Reg α U k (fun x => (f x, g x)) := by
  refine ((hf.clm ho (.inl ℝ Z W)).add (hg.clm ho (.inr ℝ Z W)) ho).congr ho ?_
  intro x _
  simp

theorem reg_sum {ι : Type} (s : Finset ι) {g : ι → V → Z} (ha : α ≤ 1) (ho : IsOpen U)
    (h : ∀ i, Reg α U k (g i)) : Reg α U k (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact reg_of_cd ha ho contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih ho

theorem reg_assemble [FiniteDimensional ℝ V] {g : V → V →L[ℝ] ℝ}
    (ha : α ≤ 1) (ho : IsOpen U) (h : ∀ v : V, Reg α U k (fun x => g x v)) :
    Reg α U k g := by
  let b := Module.finBasis ℝ V
  have hr := reg_sum Finset.univ ha ho (fun i => (h (b i)).clm ho
    (ContinuousLinearMap.toSpanSingleton ℝ (b.coord i).toContinuousLinearMap))
  refine hr.congr ho ?_
  intro x _
  ext v
  simp only [sum_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, smul_eq_mul]
  conv => lhs; rw [← b.sum_repr v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
  rfl

end MAKH.Boot
