module

public import MAKH.CTWRealPDE

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

omit [InnerProductSpace ℝ V] in
theorem LocalHolder.clm (h : LocalHolder α U f) (L : Z →L[ℝ] W) :
    LocalHolder α U (fun x => L (f x)) := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := h x hx
  refine ⟨s, hs, ‖L‖₊ * C, ?_⟩
  simpa only [one_mul, NNReal.coe_one, NNReal.rpow_one] using! (holderWith_one.mpr L.lipschitzWith).comp_holderOnWith hC

omit [InnerProductSpace ℝ V] [NormedSpace ℝ Z] in
theorem LocalHolder.add {g : V → Z} (hf : LocalHolder α U f) (hg : LocalHolder α U g) :
    LocalHolder α U (fun x => f x + g x) := by
  intro x hx
  obtain ⟨s, hs, C, hC⟩ := hf x hx
  obtain ⟨t, ht, B, hB⟩ := hg x hx
  refine ⟨s ∩ t, inter_mem hs ht, C+B, ?_⟩
  intro y hy z hz
  simp only [ENNReal.coe_add, add_mul]
  exact (edist_add_add_le _ _ _ _).trans (add_le_add (hC y hy.1 z hz.1) (hB y hy.2 z hz.2))

theorem LocalHolder.of_one (ha : α ≤ 1) (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    LocalHolder α U f := by
  intro x hx
  obtain ⟨C, s, hs, h⟩ := (hf.contDiffAt (ho.mem_nhds hx)).exists_lipschitzOnWith
  have hb : ∀ y ∈ s ∩ Metric.eball x 1, ∀ z ∈ s ∩ Metric.eball x 1, edist y z ≤ ((2:ℝ≥0) : ENNReal) := by
    intro y hy z hz
    apply (edist_triangle y x z).trans
    rw [edist_comm x z]
    exact (add_le_add (Metric.mem_eball.mp hy.2).le (Metric.mem_eball.mp hz.2).le).trans (by norm_num)
  exact ⟨_, inter_mem hs (Metric.eball_mem_nhds x one_pos), _,
    (h.holderOnWith.mono inter_subset_left).of_le hb ha⟩

def Reg (α : ℝ≥0) (U : Set V) (k : ℕ) {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (f : V → Z) : Prop :=
  Nat.rec (motive := fun _ => ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    (V → Y) → Prop)
    (fun {_} [_] [_] g => ContDiffOn ℝ 0 g U ∧ LocalHolder α U g)
    (fun _ P {_} [_] [_] g => DifferentiableOn ℝ g U ∧ P (fderiv ℝ g)) k f

theorem reg_succ : Reg α U (k+1) f ↔ DifferentiableOn ℝ f U ∧ Reg α U k (fderiv ℝ f) :=
  Iff.rfl

theorem reg_zero : Reg α U 0 f ↔ ContDiffOn ℝ 0 f U ∧ LocalHolder α U f := Iff.rfl

theorem Reg.cd (hf : Reg α U k f) (ho : IsOpen U) : ContDiffOn ℝ k f U := by
  induction k generalizing Z with
  | zero => exact (reg_zero.mp hf).1
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨(reg_succ.mp hf).1, by simp, ih (reg_succ.mp hf).2⟩

theorem reg_of_cd (ha : α ≤ 1) (ho : IsOpen U) (hf : ContDiffOn ℝ (k+1) f U) :
    Reg α U k f := by
  induction k generalizing Z with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hf
    exact reg_zero.mpr ⟨hf.of_le (by simp), LocalHolder.of_one ha ho hf⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hf
    exact reg_succ.mpr ⟨hf.differentiableOn (by simp),
      ih (hf.fderiv_of_isOpen ho le_rfl)⟩

theorem Reg.lower (hf : Reg α U (k+1) f) (ha : α ≤ 1) (ho : IsOpen U) :
    Reg α U k f :=
  reg_of_cd ha ho (by simpa only [Nat.cast_succ] using hf.cd ho)

theorem Reg.congr {g : V → Z} (hf : Reg α U k f) (ho : IsOpen U) (h : EqOn g f U) :
    Reg α U k g := by
  induction k generalizing Z with
  | zero =>
    refine reg_zero.mpr ⟨(reg_zero.mp hf).1.congr h, ?_⟩
    intro x hx
    obtain ⟨s, hs, C, hC⟩ := (reg_zero.mp hf).2 x hx
    refine ⟨s ∩ U, inter_mem hs (ho.mem_nhds hx), C, ?_⟩
    intro y hy z hz
    rw [h hy.2, h hz.2]
    exact hC y hy.1 z hz.1
  | succ k ih =>
    refine reg_succ.mpr ⟨(reg_succ.mp hf).1.congr h, ih (reg_succ.mp hf).2 ?_⟩
    intro x hx
    exact (h.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq
end MAKH.Boot
