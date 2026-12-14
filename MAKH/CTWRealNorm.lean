module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import MAKH.CTWRealAlgebra

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

instance ring (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    NormedRing (space M α) := Subalgebra.normedRing (𝕜 := ℝ) (E := Carrier M) (space M α)

instance algebra (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    NormedAlgebra ℝ (space M α) := Subalgebra.toNormedAlgebra (𝕜 := ℝ) (A := Carrier M) (space M α)

theorem mat_bound {x y w B C : ℝ} (h₁ : ‖x‖ ≤ B) (h₂ : ‖y‖ ≤ B)
    (hd : ‖w * (x-y)‖ ≤ C) : ‖mat w x y‖ ≤ B+C := by
  have hc := (norm_nonneg _).trans hd
  have hb := (norm_nonneg _).trans h₁
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hb hc)
  intro v
  rw [mat_apply, norm_prod_le_iff, add_mul]
  refine ⟨(norm_add_le _ _).trans ?_, ?_⟩
  · simp only [norm_mul x, norm_mul (w * (x-y))]
    exact add_le_add (mul_le_mul h₁ (norm_fst_le v) (norm_nonneg _) hb)
      (mul_le_mul hd (norm_snd_le v) (norm_nonneg _) hc)
  · simpa only [norm_mul] using (mul_le_mul h₂ (norm_snd_le v) (norm_nonneg _) hb).trans
      (le_add_of_nonneg_right (mul_nonneg hc (norm_nonneg v)))

theorem lift_holder {C : ℝ≥0} (f : C(M,ℝ)) (hf : HolderWith C α f) :
    ∃ x : space M α, ev M α x = f ∧ ‖x‖ ≤ ‖f‖ + (C:ℝ) := by
  let g (a : WithDiscreteTopology (M × M)) :=
    let p := a.ofTopology.1
    let q := a.ofTopology.2
    mat (dist p q ^ (α:ℝ))⁻¹ (f p) (f q)
  have hg : ∀ a, ‖g a‖ ≤ ‖f‖+(C:ℝ) := by
    rintro ⟨p,q⟩
    apply mat_bound (f.norm_coe_le_norm p) (f.norm_coe_le_norm q)
    by_cases h : p = q
    · simp [h]
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (dist p q ^ (α:ℝ))⁻¹),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr h) _), mul_comm]
    simpa only [dist_eq_norm] using hf.dist_le p q
  let G := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g (‖f‖+(C:ℝ)) hg
  refine ⟨⟨(f,G),fun _ _ => rfl⟩,rfl,?_⟩
  change ‖(f,G)‖ ≤ _
  exact norm_prod_le_iff.mpr ⟨le_add_of_nonneg_right C.coe_nonneg,
    (BoundedContinuousFunction.norm_le (by positivity)).mpr hg⟩

theorem holder (x : space M α) : HolderWith ‖x‖₊ α (ev M α x) := by
  intro p q
  rw [edist_nndist,edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    NNReal.coe_rpow, ← dist_nndist, ← dist_nndist]
  by_cases h : p = q
  · rw [h,dist_self]; positivity
  have hd := Real.rpow_pos_of_pos (dist_pos.mpr h) (α:ℝ)
  rw [Real.dist_eq, ← Real.norm_eq_abs, mul_comm, ← inv_mul_le_iff₀ hd,
    ← Real.norm_of_nonneg (inv_pos.mpr hd).le, ← norm_mul]
  have hm := ((x.val.2.norm_coe_le_norm (WithTopology.toTopology ⊥ (p,q))).trans
    (norm_snd_le x.val))
  rw [x.property p q] at hm
  have hb := (mat (dist p q ^ (α:ℝ))⁻¹ (x.val.1 p) (x.val.1 q)).le_opNorm (0,1)
  have hs := ((norm_fst_le _).trans hb).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  change _ ≤ ‖x.val‖
  simpa [mat_apply,Prod.norm_def,ev] using hs

theorem range_iff (f : C(M,ℝ)) :
    f ∈ Set.range (ev M α) ↔ MemHolder α f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,holder x⟩
  · rintro ⟨C,hC⟩
    obtain ⟨x,hx,_⟩ := lift_holder f hC
    exact ⟨x,hx⟩

end MAKH.CTW.HSpace
