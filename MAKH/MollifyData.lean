module

public import MAKH.MollifyMetric

@[expose] public section

/-! Smooth right-hand sides for MA §4.2 on a compact smooth Riemannian manifold. -/

noncomputable section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace MAKH.Mollify

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- MA §4.2. A family of smooth approximants with the same scaled upper
modulus for every input with the specified bound and the given modulus.
Both integral conditions are preserved, also for discontinuous majorants. -/
theorem riemannian_smooth_approximation {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : M → ℝ) (Ω : ℝ → ℝ) (R : ℝ), IsDataModulus F Ω R →
      (∀ x, |F x| ≤ A) →
      (DiniAt Ω R 1 → DiniAt (scaled C Ω) (R/C) 1) ∧
      (DiniAt Ω R (1/2) → DiniAt (scaled C Ω) (R/C) (1/2)) ∧
      ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧ IsDataModulus (G n) (scaled C Ω) (R/C) := by
  obtain ⟨C,hC,hg⟩ := smooth_approximation (riemannian_chart_distance (E := E) (M := M)) ha
  refine ⟨C,hC,?_⟩
  intro F Ω R hm hb
  exact ⟨scaled_dini hC hm.1 hm.2.2.2.1 hm.2.2.1,
    scaled_root_dini hC hm.1 hm.2.2.2.1 hm.2.2.1, hg F Ω R hm hb⟩

/-- Hölder data on the whole space have a uniform global bound
with the original exponent. The bound is simultaneous over the input family. -/
theorem riemannian_holder_approximation {A H α : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hα : 0 < α) (h1 : α ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧
        ∀ x y, |G n x - G n y| ≤ B * dist x y ^ α := by
  obtain ⟨C,hC,hg⟩ := smooth_approximation (riemannian_chart_distance (E := E) (M := M)) ha
  let Ω (r : ℝ) := H * r^α
  have hc : 0 < C := zero_lt_one.trans_le hC
  let B := max (C*(H*C ^ α + 1)) (2*A/(1/C)^α)
  refine ⟨B, le_trans (by positivity : 0 ≤ C*(H*C ^ α+1)) (le_max_left _ _), ?_⟩
  intro F hb hf
  have hm : IsDataModulus F Ω 1 := by
    have ho : Continuous Ω := continuous_const.mul (Real.continuous_rpow_const hα.le)
    have hz : Ω 0 = 0 := by simp [Ω, Real.zero_rpow hα.ne']
    refine ⟨one_pos,le_rfl,fun r hr => mul_nonneg hh (Real.rpow_nonneg hr.1 _),?_,hz,?_,
      fun x y _ => hf x y⟩
    · exact fun _ hr _ _ hrs => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1 hrs hα.le) hh
    · have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (ho.tendsto 0)
      rwa [hz] at ht
  obtain ⟨G,hlim,hn⟩ := hg F Ω 1 hm hb
  refine ⟨G,hlim,fun n => ?_⟩
  obtain ⟨hsm,hb',he,hmod⟩ := hn n
  refine ⟨hsm,hb',he,?_⟩
  intro x y
  rcases le_total (dist x y) (1/C) with hxy|hxy
  · have hlocal := scaled_holder (Ω := Ω) (H := H) hC zero_lt_one le_rfl hα h1
      (fun _ _ => le_rfl) _ ⟨dist_nonneg,hxy⟩
    exact ((hmod.2.2.2.2.2.2 x y hxy).trans hlocal).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  have hpow := Real.rpow_le_rpow (by positivity) hxy hα.le
  calc
    _ ≤ |G n x| + |G n y| := abs_sub _ _
    _ ≤ 2*A := by linarith [hb' x, hb' y]
    _ = (2*A / (1/C)^α) * (1/C)^α := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ B * dist x y ^ α :=
      mul_le_mul (le_max_right _ _) hpow (by positivity) (by unfold B; positivity)

end MAKH.Mollify
