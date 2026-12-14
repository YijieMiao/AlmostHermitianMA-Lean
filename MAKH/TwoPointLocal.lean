module

public import MAKH.MollifyMetric

@[expose] public section
noncomputable section
open Bundle Set Manifold Filter Metric
open scoped ENNReal NNReal ContDiff Topology
namespace MAKH.TwoPoint.Local
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]


local notation "IM" => 𝓘(ℝ,E)

private theorem chart_gradient (hd : MAKH.Mollify.ChartDistance E M) (x : M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ y in 𝓝 x,
      ∀ (φ : M → ℝ) (L : ℝ), 0 ≤ L → MDifferentiable IM 𝓘(ℝ) φ →
      (∀ u v, |φ u - φ v| ≤ L*dist u v) → ‖mfderiv IM 𝓘(ℝ) φ y‖ ≤ L*A := by
  obtain ⟨C,hCp,hC⟩ := eventually_norm_mfderiv_extChartAt_lt IM x
  obtain ⟨B,hB,_,V,hV,hv⟩ := hd x
  have hB' := zero_le_one.trans hB
  let e := extChartAt IM x
  have he : ContinuousAt e x := continuousAt_extChartAt x
  have hn : ∀ᶠ y in 𝓝 x, V ∈ 𝓝 (e y) := he.eventually (eventually_eventually_nhds.mpr hV)
  refine ⟨B*C,mul_nonneg hB' hCp.le,?_⟩
  filter_upwards [hC,hn,chart_source_mem_nhds E x] with y hy hvy hxy
  intro φ L hL hφ hl
  let u := φ ∘ e.symm
  have hLip : LipschitzOnWith ⟨L*B,mul_nonneg hL hB'⟩ u V := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.dist_eq]
    exact (hl _ _).trans ((mul_le_mul_of_nonneg_left (hv a ha b hb) hL).trans_eq
      (mul_assoc L B (dist a b)).symm)
  have hder : ‖fderiv ℝ u (e y)‖ ≤ L*B := norm_fderiv_le_of_lipschitzOn ℝ hvy hLip
  have eq : φ =ᶠ[𝓝 y] u ∘ e := by
    filter_upwards [(chartAt E x).open_source.mem_nhds hxy] with z hz
    exact congrArg φ (e.left_inv (by simpa [e,mfld_simps] using hz)).symm
  have he' : e.target ∈ 𝓝 (e y) := by
    simpa [e,mfld_simps] using (chartAt E x).open_target.mem_nhds ((chartAt E x).map_source hxy)
  have hξ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ) u (e y) :=
    (hφ _).comp _ ((contMDiffOn_extChartAt_symm (I:=IM) (n:=1) x).contMDiffAt
      he' |>.mdifferentiableAt one_ne_zero)
  let U : TangentSpace IM y →L[ℝ] E := mfderiv IM 𝓘(ℝ,E) e y
  have hchart : ‖U‖ ≤ C := hy.le
  rw [eq.mfderiv_eq,mfderiv_comp _ hξ (mdifferentiableAt_extChartAt hxy),mfderiv_eq_fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [norm_tangentSpace_vectorSpace]
  change ‖fderiv ℝ u (e y) (U X)‖ ≤ _
  apply ((fderiv ℝ u (e y)).le_opNorm _).trans
  rw [← mul_assoc,mul_assoc (L*B)]
  exact mul_le_mul hder ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hchart
    (norm_nonneg _))) (norm_nonneg _) (by positivity)

/-- A single comparison constant for all scalar potentials and Lipschitz constants. -/
theorem gradient_from_lipschitz [CompactSpace M] (hd : MAKH.Mollify.ChartDistance E M) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (φ : M → ℝ) (L : ℝ), 0 ≤ L → MDifferentiable IM 𝓘(ℝ) φ →
      (∀ u v, |φ u - φ v| ≤ L*dist u v) → ∀ x, ‖mfderiv IM 𝓘(ℝ) φ x‖ ≤ L*G := by
  choose A hA hu using chart_gradient hd
  let U (x : M) := {y | ∀ (φ : M → ℝ) (L : ℝ), 0 ≤ L → MDifferentiable IM 𝓘(ℝ) φ →
      (∀ u v, |φ u - φ v| ≤ L*dist u v) → ‖mfderiv IM 𝓘(ℝ) φ y‖ ≤ L*A x}
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hu x)
  refine ⟨∑ x ∈ t, A x,Finset.sum_nonneg (fun x _ => hA x),?_⟩
  intro φ L hL hφ hl x
  obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hyt,hxy⟩ := mem_iUnion.mp hy
  exact (hxy φ L hL hφ hl).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun z _ => hA z) hyt) hL)

end MAKH.TwoPoint.Local








namespace MAKH.TwoPoint.Local
open MAKH MAKH.Mollify
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]

/-- Hölder data on the whole space have a uniform global bound
with the original exponent. The bound is simultaneous over the input family. -/
theorem riemannian_holder_approximation (hd : ChartDistance E M) {A H α : ℝ} (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hα : 0 < α) (h1 : α ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      ∃ G : ℕ → M → ℝ, TendstoUniformly G F atTop ∧
      ∀ n, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (G n) ∧ (∀ x, |G n x| ≤ A) ∧
        (∀ x, |G n x - F x| ≤ 1 / ((n:ℝ)+1)) ∧
        ∀ x y, |G n x - G n y| ≤ B * dist x y ^ α := by
  obtain ⟨C,hC,hg⟩ := smooth_approximation hd ha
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

end MAKH.TwoPoint.Local
