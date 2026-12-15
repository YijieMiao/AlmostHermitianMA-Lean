module

public import Paper.Effective
public import Paper.LimitC1

/-! Pointwise divergence of the real Hessian at the prescribed centre
and C¹ convergence for general nondecreasing upper moduli. -/

@[expose] public section
open TauCeti.Manifold Manifold
open MAKH.ABEffective MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Mollify MAKH.ABSharp
open Bundle Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.AB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000


open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Metric MAKH.Chart MAKH.Frozen



omit [IsRiemannianManifold 𝓘(ℝ,V) M] [ConnectedSpace M] in
/-- The trace estimate is applied at the prescribed point, without taking
a supremum over the manifold. -/
theorem hessian_at_center_of_trace
    (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    {U τ : ℕ → M → ℝ} {o : M} {H : ℝ}
    (hs : ∀ i, ContMDiff I₀ 𝓘(ℝ) 2 (U i))
    (ht : ∀ i, TraceDensity n hw hχ (U i) (τ i))
    (hH : ∀ i, |U i o| + ‖mfderiv I₀ 𝓘(ℝ) (U i) o‖ ≤ H)
    (hlim : Tendsto (fun i => τ i o) atTop atTop) :
    Tendsto (fun i => ‖CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ (U i)) o‖)
      atTop atTop := by
  obtain ⟨K,D,hK,_,hb⟩ := trace_of_jets hd hJ hw hχ hg
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [hlim.eventually (eventually_gt_atTop
    (n * ((1 + max a 0 + |H| * D / 2) * K)))] with i hi
  by_contra! he
  have hh := (norm_hessian_iff (φ:=U i) (x:=o) (le_max_right a 0)).mp
    (he.le.trans (le_max_left _ _))
  have hG : ‖mvfderiv I₀ (U i) o‖ ≤ |H| := by
    rw [← norm_mgradient_eq_norm_mvfderiv]
    exact (mgradient_norm_le (U i) o).trans
      (((le_add_of_nonneg_left (abs_nonneg _)).trans (hH i)).trans (le_abs_self _))
  exact (not_le_of_gt hi) ((le_abs_self _).trans
    (hb _ _ _ _ (hs i) (ht i) (abs_nonneg _) (le_max_right a 0) o hG hh))

theorem effective_sharp_C1
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hz : Ω 0 = 0) (ht : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (hi : ¬ DiniAt (eff Ω) r₀ 1) (o : M) : SharpSequenceC1 n hw hχ K r₀ Ω o := by
  have hnn : ∀ t ∈ Icc 0 r₀, 0 ≤ Ω t := fun _ h =>
    hz.symm.le.trans (hm (left_mem_Icc.mpr hr.1.le) h h.1)
  have hme := eff_mono hnn hm
  obtain ⟨Z,hU,H,hH⟩ := build_cutoffs_with_C1 hd hn hJ hw hχ hg hK hr hme (eff_zero Ω) o
  obtain ⟨hdata,F,hconv,ha,hf,hno⟩ := limiting_obstruction_scale hd hn hJ Z.unit Z.scale
    hr.2 Z.small Z.leading Z.bound hme (fun h₁ h₂ => eff_scale_min hnn hm h₁ h₂) (eff_zero Ω)
    (eff_tendsto_zero hr.1 hnn ht) hi Z.delta Z.amplitude Z.modulus
    Z.solved Z.potential Z.localized Z.correction Z.logs Z.annulus Z.remainder
  obtain ⟨⟨τ,hτ,htop⟩,hhess⟩ := trace_hessian_diverge hd hn hJ hg Z.solved
    Z.smooth Z.scale Z.small Z.leading (hme.mono Ioc_subset_Icc_self)
    (fun _ h => eff_nonneg hnn (Ioc_subset_Icc_self h)) hi Z.nonzero Z.center
  have enlarge {u : M → ℝ} (h : IsDataModulus u (eff Ω) r₀) :=
    class_enlarge h hm hz ht (fun _ h' => eff_le hnn h')
  refine ⟨Z.U,Z.A,Z.b,τ,F,H,hU,?_,hH,hconv,ha,enlarge hf,htop,hhess,hno⟩
  exact fun i => ⟨⟨Z.solved i,Z.smooth i,Z.smoothData i,(hdata i).1,enlarge (hdata i).2⟩,hτ i⟩


def SharpAtCenter (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K r₀ : ℝ) (Ω : ℝ → ℝ) (o : M) : Prop :=
  ∃ (U A : ℕ → M → ℝ) (b : ℝ) (τ : ℕ → M → ℝ) (F : M → ℝ) (H : ℝ),
    ConvergesC1 V U ∧
    (∀ i, SmoothClass n hw hχ K r₀ Ω (U i) (A i) b ∧ TraceDensity n hw hχ (U i) (τ i)) ∧
    (∀ i x, |U i x| + ‖mfderiv I₀ 𝓘(ℝ) (U i) x‖ ≤ H) ∧
    TendstoUniformly A F atTop ∧ (∀ x, |F x| ≤ K) ∧ IsDataModulus F Ω r₀ ∧
    Tendsto (fun i => τ i o) atTop atTop ∧
    Tendsto (fun i => ‖CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ (U i)) o‖)
      atTop atTop ∧
    Tendsto (fun i => hessianSup (E:=V) (U i)) atTop atTop ∧
    ¬ ∃ v c, solution n hw hχ v F c

omit [IsRiemannianManifold 𝓘(ℝ,V) M] [ConnectedSpace M] in
theorem sharpen_at_center (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    {o : M} (h : SharpSequenceC1 n hw hχ K r₀ Ω o) :
    SharpAtCenter n hw hχ K r₀ Ω o := by
  obtain ⟨U,A,b,τ,F,H,hu,hs,hH,hf,ha,hm,ht,hb,hno⟩ := h
  refine ⟨U,A,b,τ,F,H,hu,hs,hH,hf,ha,hm,ht,?_,hb,hno⟩
  exact hessian_at_center_of_trace hd hJ hw hχ hg (fun i => (hs i).1.1.1)
    (fun i => (hs i).2) (fun i => hH i o) ht

theorem effective_nonDini_at_center
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hz : Ω 0 = 0) (ht : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (hi : ¬ DiniAt (eff Ω) r₀ 1) (o : M) : SharpAtCenter n hw hχ K r₀ Ω o := by
  exact sharpen_at_center hd hJ hw hχ hg
    (effective_sharp_C1 hd hn hJ hw hχ hg hK hr hm hz ht hi o)

theorem theorem_B_nonDini_at_center
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀))
    (hi : ¬ DiniAt Ω r₀ 1) (o : M) : SharpAtCenter n hw hχ K r₀ Ω o := by
  exact sharpen_at_center hd hJ hw hχ hg
    (theorem_B_nonDini_C1 hd hn hJ hw hχ hg hK hr hm hc hz hΩ hi o)

end MAKH.AB
