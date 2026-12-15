module

public import DiniEndpoint.ABLocalCutoffs
public import DiniEndpoint.ABRescaleUniform
public import DiniEndpoint.ABLocalExtend
public import DiniEndpoint.ABScaleChoice
public import MAKH.CTWRealSolve
public import MAKH.MollifyMetric

/-! The blowup and failure of solvability are realized by a single sequence. -/
@[expose] public section
open MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Mollify MAKH.ABSharp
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

def SharpSequence (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K r₀ : ℝ) (Ω : ℝ → ℝ) (o : M) : Prop :=
  ∃ (U A : ℕ → M → ℝ) (b : ℝ) (τ : ℕ → M → ℝ) (F : M → ℝ) (H : ℝ),
    (∀ i, SmoothClass n hw hχ K r₀ Ω (U i) (A i) b ∧ TraceDensity n hw hχ (U i) (τ i)) ∧
    (∀ i x, |U i x| + ‖mfderiv I₀ 𝓘(ℝ) (U i) x‖ ≤ H) ∧
    TendstoUniformly A F atTop ∧ (∀ x, |F x| ≤ K) ∧ IsDataModulus F Ω r₀ ∧
    Tendsto (fun i => τ i o) atTop atTop ∧
    Tendsto (fun i => hessianSup (E:=V) (U i)) atTop atTop ∧
    ¬ ∃ v c, solution n hw hχ v F c

theorem Cutoffs.sharp
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀))
    (hi : ¬ DiniAt Ω r₀ 1) {o : M}
    (Z : Cutoffs n hw hχ K r₀ Ω o)
    (hc1 : ∃ H : ℝ, ∀ i x, |Z.U i x| + ‖mfderiv I₀ 𝓘(ℝ) (Z.U i) x‖ ≤ H) :
    SharpSequence n hw hχ K r₀ Ω o := by
  obtain ⟨H,hH⟩ := hc1
  have hnn (t : ℝ) (ht : t ∈ Icc 0 r₀) : 0 ≤ Ω t :=
    hz.symm.le.trans (hm (left_mem_Icc.mpr hr.1.le) ht ht.1)
  have ht : Tendsto Ω (𝓝[>] 0) (𝓝 0) := by
    have hh := (hΩ 0 (left_mem_Icc.mpr hr.1.le)).tendsto
    rw [hz] at hh
    exact hh.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT hr.1) Ioc_subset_Icc_self))
  obtain ⟨hdata,F,hconv,ha,hf,hno⟩ := limiting_obstruction hd hn hJ Z.unit Z.scale
    hr.2 Z.small Z.leading Z.bound hm hc hz ht hi Z.delta Z.amplitude Z.modulus
    Z.solved Z.potential Z.localized Z.correction Z.logs Z.annulus Z.remainder
  obtain ⟨⟨τ,hτ,htop⟩,hhess⟩ := trace_hessian_diverge hd hn hJ hg Z.solved
    Z.smooth Z.scale Z.small Z.leading (hm.mono Ioc_subset_Icc_self)
    (fun t h => hnn t (Ioc_subset_Icc_self h)) hi Z.nonzero Z.center
  have hclass (k : ℕ) : SmoothClass n hw hχ K r₀ Ω (Z.U k) (Z.A k) Z.b :=
    ⟨Z.solved k,Z.smooth k,Z.smoothData k,hdata k⟩
  exact ⟨Z.U,Z.A,Z.b,τ,F,H,fun k => ⟨hclass k,hτ k⟩,hH,hconv,ha,hf,htop,hhess,hno⟩


/-- The chart, reference solution, scales and matrix errors are constructed
on the given background. No Dini hypothesis is used at this stage. -/
theorem build_cutoffs
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hz : Ω 0 = 0) (o : M) :
    ∃ Z : Cutoffs n hw hχ K r₀ Ω o, ∃ H : ℝ, ∀ i x,
      |Z.U i x| + ‖mfderiv I₀ 𝓘(ℝ) (Z.U i) x‖ ≤ H := by
  have : IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=V)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  have hn' : 0 < n := by omega
  let i₀ : Fin n := ⟨0,hn'⟩
  obtain ⟨u,b,hu,hs⟩ := CTW.smooth_exists hd hn' hJ hw hχ hg 0 contMDiff_const
  obtain ⟨d⟩ := chartDiagonal_exists hd hJ hs o i₀
  obtain ⟨a,ha,hv⟩ := columns_near (o:=o) hd hJ hs d.v d.normalized
  obtain ⟨T,hT,hf⟩ := exists_fits (E:=V) o (lt_min ha zero_lt_one)
  obtain ⟨L,hL,hfield⟩ := uniform_fields d hn hJ hu hs hT.1 hf
  obtain ⟨B,hB,hext⟩ := UnitFields.extend d Ω hL
    (show T ∈ Ioc 0 1 from ⟨hT.1,hT.2.trans (min_le_right _ _)⟩) hf riemannian_chart_distance
  obtain ⟨r,C,hlog⟩ := log_bounds (Matrix.PosDef.one (n:=Fin n) (R:=ℂ))
  obtain ⟨R,hR,ε,hε,hδ,hβ,hδ',hamp,hmod⟩ :=
    choose_scales (C:=C) hT.1 hlog.radius hr.1 hB hK hm hz
  have hRT : R ∈ Ioc 0 T := ⟨hR.1,hR.2.trans (min_le_left _ _)⟩
  obtain ⟨q⟩ := hfield Ω R ε hRT hδ
  obtain ⟨p⟩ := hext R hRT ε q
  exact p.cutoffs hd hn hJ hu hs hB hlog ⟨hR.1,hR.2.trans (min_le_right _ _)⟩ hε
    ((closedBall_subset_closedBall hRT.2).trans hf)
    (fun z hmz => hv z (closedBall_subset_closedBall
      (hRT.2.trans (hT.2.trans (min_le_left _ _))) hmz)) hδ hβ hδ' hamp hmod

/-- The last assertion of Theorem B, including uniform C¹ control, blowup
at any specified point, and nonexistence for the uniform limit. -/
theorem theorem_B_nonDini
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀))
    (hi : ¬ DiniAt Ω r₀ 1) (o : M) : SharpSequence n hw hχ K r₀ Ω o := by
  obtain ⟨Z,hZ⟩ := build_cutoffs hd hn hJ hw hχ hg hK hr hm hz o
  exact Cutoffs.sharp hd hn hJ hw hχ hg hr hm hc hz hΩ hi Z hZ

/-- The reverse directions in Theorem B are unconditional. -/
theorem theorem_B_necessity
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀)) :
    ((∃ T : ℝ, ∀ u F b, SmoothClass n hw hχ K r₀ Ω u F b →
      ∀ τ, TraceDensity n hw hχ u τ → ∀ x, τ x ≤ T) →
      DiniAt Ω r₀ 1) ∧
    ((∃ H : ℝ, ∀ u F b, SmoothClass n hw hχ K r₀ Ω u F b →
      hessianSup (E:=V) u ≤ H) → DiniAt Ω r₀ 1) ∧
    ((∀ F : M → ℝ, (∀ x, |F x| ≤ K) →
      IsDataModulus F Ω r₀ → ∃ u b, solution n hw hχ u F b) → DiniAt Ω r₀ 1) := by
  by_cases hi : DiniAt Ω r₀ 1
  · exact ⟨fun _ => hi,fun _ => hi,fun _ => hi⟩
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  obtain ⟨U,A,b,τ,F,_,ha,_,_,hk,hf,ht,hh,hno⟩ :=
    theorem_B_nonDini hd hn hJ hw hχ hg hK hr hm hc hz hΩ hi o
  refine ⟨?_,?_,fun h => (hno (h F hk hf)).elim⟩
  · rintro ⟨T,hT⟩
    obtain ⟨i,hi'⟩ := (ht.eventually (eventually_gt_atTop T)).exists
    exact (not_lt_of_ge (hT _ _ _ (ha i).1 _ (ha i).2 o) hi').elim
  · rintro ⟨H,hH⟩
    obtain ⟨i,hi'⟩ := (hh.eventually (eventually_gt_atTop H)).exists
    exact (not_lt_of_ge (hH _ _ _ (ha i).1) hi').elim

/-- Only the forward implications require the smooth estimate. -/
theorem theorem_B_of_comparison
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀))
    (hcomp : ∀ S : ℝ, 1 ≤ S → DiniAt (scaled S Ω) (r₀/S) 1 →
      SmoothComparison n hw hχ K (r₀/S) (scaled S Ω))
    (hbase : DiniAt Ω r₀ 1 → SmoothComparison n hw hχ K r₀ Ω) :
    (DiniAt Ω r₀ 1 ↔ ∃ T : ℝ, ∀ u F b, SmoothClass n hw hχ K r₀ Ω u F b →
      ∀ τ, TraceDensity n hw hχ u τ → ∀ x, τ x ≤ T) ∧
    (DiniAt Ω r₀ 1 ↔ ∃ H : ℝ, ∀ u F b, SmoothClass n hw hχ K r₀ Ω u F b →
      hessianSup (E:=V) u ≤ H) ∧
    (DiniAt Ω r₀ 1 ↔ ∀ F : M → ℝ, (∀ x, |F x| ≤ K) →
      IsDataModulus F Ω r₀ → ∃ u b, solution n hw hχ u F b) ∧
    (¬ DiniAt Ω r₀ 1 → ∀ o : M, SharpSequence n hw hχ K r₀ Ω o) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  obtain ⟨Z,_⟩ := build_cutoffs hd hn hJ hw hχ hg hK hr hm hz o
  obtain ⟨ht,hh,he⟩ := theorem_B_of_comparison_and_cutoffs hd hn hJ hw hχ hg hK hr hm
    hc hz hΩ hcomp hbase o (fun _ => ⟨Z⟩)
  exact ⟨ht,hh,he,theorem_B_nonDini hd hn hJ hw hχ hg hK hr hm hc hz hΩ⟩

end MAKH.AB
