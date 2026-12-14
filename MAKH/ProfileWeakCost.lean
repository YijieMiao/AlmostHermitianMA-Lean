module

public import MAKH.ProfileWeak
public import MAKH.ProfileLp
public import MAKH.ProfileVariation

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace
namespace MAKH.Profile
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Testing a weakly convergent sequence against the component
functionals of a finite-dimensional projection gives norm convergence. -/
theorem weak_projection [FiniteDimensional ℝ E] {u : ℕ → H} {v : H}
    (h : ∀ L : H →L[ℝ] ℝ, Tendsto (fun i ↦ L (u i)) atTop (𝓝 (L v)))
    (T : H →L[ℝ] E) : Tendsto (fun i ↦ T (u i)) atTop (𝓝 (T v)) := by
  let e := stdOrthonormalBasis ℝ E
  have ht (j) : Tendsto (fun i ↦ ⟪e j,T (u i)⟫) atTop (𝓝 ⟪e j,T v⟫) :=
    h ((innerSL ℝ (e j)).comp T)
  have hs := tendsto_finsetSum Finset.univ (fun j _ ↦ (ht j).smul_const (e j))
  simpa only [e.sum_repr'] using hs

/-- Exact energy-defect identity and lower semicontinuity at a weak limit. -/
theorem weak_energy_defect [FiniteDimensional ℝ E] {u : ℕ → H} {v : H}
    (h : ∀ L : H →L[ℝ] ℝ, Tendsto (fun i ↦ L (u i)) atTop (𝓝 (L v)))
    {T : H →L[ℝ] E} {P B : ℝ} (hB : 0 ≤ B)
    (hp : Tendsto (fun i ↦ energy T B (u i)) atTop (𝓝 P)) :
    energy T B v ≤ P ∧
    Tendsto (fun i ↦ ‖u i - v‖ ^ 2) atTop (𝓝 ((P - energy T B v)/(1+B))) := by
  have hb : 0 < 1 + B := by positivity
  have ht := ((weak_projection h T).norm.pow 2).const_mul B
  have he := (hp.add ht).div_const (1+B)
  have hn : Tendsto (fun i ↦ ‖u i‖ ^ 2) atTop (𝓝 ((P + B * ‖T v‖ ^ 2)/(1+B))) := by
    refine he.congr' (Eventually.of_forall fun i ↦ ?_)
    simp only [energy,sub_add_cancel]
    field_simp
  have hd := weak_defect h hn
  rw [show (P + B * ‖T v‖ ^ 2)/(1+B) - ‖v‖^2 = (P - energy T B v)/(1+B) by
    unfold energy
    field_simp
    ring] at hd
  have hnn := (le_div_iff₀ hb).mp (ge_of_tendsto hd (Eventually.of_forall fun _ ↦ sq_nonneg _))
  rw [zero_mul] at hnn
  exact ⟨sub_nonneg.mp hnn,hd⟩

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [CompleteSpace E]
  {z : α → ℝ} {σ ρ B P : ℝ}

/-- Polarization of the original integral cost on L² classes. -/
theorem cost_polarization (hz : MemLp z 2 μ) (hσ : 0 < σ)
    (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2) (B : ℝ) (u v : Lp E 2 μ) :
    (cost μ z B ⇑(u+v) - cost μ z B u - cost μ z B v) / 2 =
      ∫ x, ⟪(1+B) • u x - B • (z x • coeff μ z u), v x⟫ ∂μ := by
  obtain ⟨T,ht,_,he⟩ := l2_projection (E:=E) hz hσ hs
  have hcross : Integrable (fun x ↦ ⟪u x,v x⟫) μ := by
    apply ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).mono'
      ((Lp.memLp u).aestronglyMeasurable.inner (Lp.memLp v).aestronglyMeasurable)
    exact Eventually.of_forall fun x ↦ norm_inner_le_norm _ _
  have hm : Integrable (fun x ↦ z x • v x) μ := by
    apply (hz.norm.integrable_mul (Lp.memLp v).norm).mono'
      (hz.aestronglyMeasurable.smul (Lp.memLp v).aestronglyMeasurable)
    exact Eventually.of_forall fun x ↦ (norm_smul _ _).le
  have hf (x) : ⟪(1+B) • u x - B • (z x • coeff μ z u), v x⟫ =
      (1+B) * ⟪u x,v x⟫ - B * ⟪coeff μ z u,z x • v x⟫ := by
    simp only [inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  simp_rw [hf]
  rw [integral_sub (hcross.const_mul _) ((hm.const_inner _).const_mul _),
    integral_const_mul,integral_const_mul,integral_inner hm,coeff_moment hσ hs,
    ← L2.inner_def,← he,← he,← he]
  simp only [energy,map_add,norm_add_sq_real]
  simp only [ht,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Weak passage in the constrained space of the paper, with the actual
L² cost and pointwise ball constraint. -/
theorem feasible_weak_limit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]
    (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (u : ℕ → Lp E 2 μ) (hu : ∀ i, u i ∈ feasible μ ρ)
    (hp : Tendsto (fun i ↦ cost μ z B (u i)) atTop (𝓝 P)) :
    ∃ v ∈ feasible (E:=E) μ ρ, ∃ p : ℕ → ℕ, StrictMono p ∧
      (∀ L : Lp E 2 μ →L[ℝ] ℝ, Tendsto (fun i ↦ L (u (p i))) atTop (𝓝 (L v))) ∧
      Tendsto (fun i ↦ coeff μ z (u (p i))) atTop (𝓝 (coeff μ z v)) ∧
      cost μ z B v ≤ P ∧
      Tendsto (fun i ↦ ‖u (p i) - v‖ ^ 2) atTop (𝓝 ((P - cost μ z B v)/(1+B))) := by
  have hb (i) : ‖u i‖ ≤ ρ := by
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hρ (hu i).2
  obtain ⟨v,hv,p,hp',h⟩ := weak_subsequence u ρ hb feasible_closed feasible_convex hu
  obtain ⟨T,ht,_,he⟩ := l2_projection (E:=E) hz hσ hs
  refine ⟨v,hv,p,hp',h,?_,?_⟩
  · have hl := (weak_projection h T).const_smul σ⁻¹
    simpa only [ht,inv_smul_smul₀ hσ.ne'] using hl
  · rw [← he]
    exact weak_energy_defect h hB (by simpa only [he,Function.comp_def] using hp.comp hp'.tendsto_atTop)

end MAKH.Profile
