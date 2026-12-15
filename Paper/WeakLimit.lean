module

public import DiniEndpoint.ABFirstGeodesic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

/-! The distributional limit in Section 5.5 on a compact manifold.
The test field can be any smooth field. Multiplying it by a cutoff
equal to one near the support of the test function localizes the formula. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Set Filter Topology
open scoped ContDiff Manifold
namespace MAKH.AB.Section55

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {u ζ : M → ℝ} {X : (x : M) → TangentSpace I x}

local notation "D" => CovariantDerivative.leviCivitaConnection I M
local notation "volₘ" => riemannianVolume I M

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem acceleration (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContMDiff I I.tangent ∞ (T% (fun x => D X x (X x))) := by
  have h := CovariantDerivative.contMDiffOn_leviCivitaConnection (I := I)
    (n := ∞) (m := ∞) (k := ∞) isOpen_univ (by simp) (by simp)
    (σ := X) (by simpa using hX.contMDiffOn (s := Set.univ))
  exact contMDiffOn_univ.mp (h.clm_bundle_apply hX.contMDiffOn)

omit [I.Boundaryless] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
theorem along (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => mvfderiv I u x (X x)) :=
  (hu.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem hessian_parts (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hz : ContMDiff I 𝓘(ℝ) ∞ ζ) :
    (∫ x, ζ x * hessian I u x (X x) (X x) ∂volₘ) =
      -∫ x, (divergence I (fun y => ζ y • X y) x * mvfderiv I u x (X x) +
        ζ x * mvfderiv I u x (D X x (X x))) ∂volₘ := by
  let Y := fun x => ζ x • X x
  have hY : ContMDiff I I.tangent ∞ (T% Y) := hz.smul_section hX
  have hf := along hu hX
  have hd := (contMDiff_divergence (I := I) (n := 0) (m := ∞) (k := ∞) (X := Y)
    (by simp) (by simp) (hY.of_le (by simp))).continuous
  have h1 := ((along hf hY).continuous).integrable_of_hasCompactSupport
    (μ := volₘ) (.of_compactSpace _)
  have h2 := (hz.continuous.mul (along hu (acceleration hX)).continuous).integrable_of_hasCompactSupport
    (μ := volₘ) (.of_compactSpace _)
  have h3 := (hf.continuous.mul hd).integrable_of_hasCompactSupport
    (μ := volₘ) (.of_compactSpace _)
  have hparts := integral_mul_divergence_of_hasCompactSupport_right
    (hf.of_le (by simp)) (hY.of_le (by simp)) (.of_compactSpace Y)
  have he (x : M) : ζ x * hessian I u x (X x) (X x) =
      mvfderiv I (fun y => mvfderiv I u y (X y)) x (Y x) -
        ζ x * mvfderiv I u x (D X x (X x)) := by
    rw [hessian_apply_eq_mvfderiv_sub x ((hu x).of_le (by simp)) X X
      ((hX x).mdifferentiableAt (by simp)), mul_sub]
    simp only [Y, map_smul, smul_eq_mul]
  simp_rw [he, mul_comm (divergence I _ _) (mvfderiv I u _ _)]
  erw [integral_sub h1 h2, integral_add h3 h2, hparts]
  ring

/-- The two directional derivatives are evaluated on fixed smooth fields.
Uniform C¹ convergence suffices, with no convergence of second derivatives. -/
theorem weak_hessian_limit {U : ℕ → M → ℝ}
    (hs : ∀ N, ContMDiff I 𝓘(ℝ) ∞ (U N)) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hc : ∀ W : (x : M) → TangentSpace I x, ContMDiff I I.tangent ∞ (T% W) →
      TendstoUniformly (fun N x => mvfderiv I (U N) x (W x))
        (fun x => mvfderiv I u x (W x)) atTop)
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hz : ContMDiff I 𝓘(ℝ) ∞ ζ) :
    Tendsto (fun N => ∫ x, ζ x * hessian I (U N) x (X x) (X x) ∂volₘ) atTop
      (𝓝 (∫ x, ζ x * hessian I u x (X x) (X x) ∂volₘ)) := by
  let Y := fun x => ζ x • X x
  let T := fun x => D X x (X x)
  let d := divergence I Y
  have hY : ContMDiff I I.tangent ∞ (T% Y) := hz.smul_section hX
  have hd : Continuous d := (contMDiff_divergence (I := I) (n := 0) (m := ∞)
    (k := ∞) (X := Y) (by simp) (by simp) (hY.of_le (by simp))).continuous
  have ht := acceleration hX
  let L := fun (v : M → ℝ) x =>
    d x * mvfderiv I v x (X x) + ζ x * mvfderiv I v x (T x)
  have hL (v) (hv : ContMDiff I 𝓘(ℝ) ∞ v) : Continuous (L v) :=
    (hd.mul (along hv hX).continuous).add (hz.continuous.mul (along hv ht).continuous)
  let b := fun x => ‖L u x‖ + (‖d x‖ + ‖ζ x‖)
  have hb : Continuous b := (hL u hu).norm.add (hd.norm.add hz.continuous.norm)
  have hi : Tendsto (fun N => ∫ x, L (U N) x ∂volₘ) atTop (𝓝 (∫ x, L u x ∂volₘ)) := by
    apply tendsto_integral_filter_of_dominated_convergence b
    · exact Eventually.of_forall fun N => (hL _ (hs N)).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp (hc X hX) 1 one_pos,
        Metric.tendstoUniformly_iff.mp (hc T ht) 1 one_pos] with N hx hy
      refine Eventually.of_forall fun x => ?_
      have h1 := (hx x).le
      have h2 := (hy x).le
      rw [dist_comm,dist_eq_norm] at h1 h2
      have de : L (U N) x = L u x + (d x * (mvfderiv I (U N) x (X x) - mvfderiv I u x (X x)) +
          ζ x * (mvfderiv I (U N) x (T x) - mvfderiv I u x (T x))) := by
        unfold L
        ring
      rw [de]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) h1)
        (mul_le_of_le_one_right (norm_nonneg _) h2)
    · exact hb.integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact Eventually.of_forall fun x =>
        (tendsto_const_nhds.mul ((hc X hX).tendsto_at x)).add
          (tendsto_const_nhds.mul ((hc T ht).tendsto_at x))
  simp_rw [fun N => hessian_parts (hs N) hX hz, hessian_parts hu hX hz]
  exact hi.neg

end MAKH.AB.Section55
