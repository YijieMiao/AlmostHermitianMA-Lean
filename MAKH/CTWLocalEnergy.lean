module

public import MAKH.CTWSolveTransport
public import MAKH.CTWLocalWeak
public import MAKH.CTWTrace
public import MAKH.CTWMeasure
public import MAKH.CTWEnergy

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold ENNReal Distributions InnerProductSpace

namespace MAKH.CTW
open SobolevH1

open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

set_option maxHeartbeats 900000 in
/-- The canonical operator always admits the variational chart identity.
This includes zero shift and requires no metric compatibility beyond the
smooth background volumes needed to transport test functions. -/
theorem chart_energy (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (s : ℝ) (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ChartEnergy n hw s y := by
  intro p L Ω hx ht T hT
  let q := fun z => (extChartAt I₀ p).symm (L.symm z)
  obtain ⟨a,b,ha,hb,hpos,htrace⟩ := local_trace hd hJ hw p L Ω ht
  have hq : ContMDiffOn 𝓘(ℝ,F₀) I₀ ∞ q Ω :=
    fun x hx => (local_param_smooth p L x (ht hx)).contMDiffWithinAt
  let c : F₀ → ℝ := fun _ => 2*s
  let f : F₀ → ℝ := fun z => -2 * y (q z)
  have hc : ContDiffOn ℝ ∞ c Ω := contDiffOn_const
  have hf : ContDiffOn ℝ ∞ f Ω := contDiffOn_const.mul
    (contMDiffOn_iff_contDiffOn.mp (hy.comp_contMDiffOn hq))
  have hβ : ContDiffOn ℝ ∞ (divergenceDrift a b) Ω := energy_drift_smooth a b ha hb
  obtain ⟨V,lo,hi,hV,hxV,he,hl,hf'⟩ :=
    local_energy_bounds hx a (divergenceDrift a b) c f ha hβ hc hf hpos
  have hsub := SetLike.coe_subset_coe.mpr hV
  have haV := fun i j => (ha i j).mono hsub
  refine ⟨V,hV,a,divergenceDrift a b,c,f,lo,hi,hxV,he,haV,hβ.mono hsub,hc.mono hsub,
    hf.mono hsub,hl,hf',?_⟩
  intro φ
  obtain ⟨ψ,hψ⟩ := chart_test p L V (ht.mono_left hsub) φ
  refine ⟨ψ,?_⟩
  intro v g hg
  have hv : ContDiffOn ℝ 2 (v ∘ q) V :=
    ((contMDiffOn_iff_contDiffOn.mp (v.contMDiff.comp_contMDiffOn hq)).mono hsub).of_le
      (by simp)
  have hgV : ContinuousOn (g ∘ q) V := (g.continuous.comp_continuousOn hq.continuousOn).mono hsub
  have hw' := (W1p.value_restrictL_ae hV (T (ofSmooth v))).trans
    (ae_restrict_of_ae_restrict_of_subset hsub (hT v).1)
  have hep := energy_trace a b (v ∘ q) (g ∘ q) s haV hv hgV
    (fun x hx => htrace v g hg x (hsub hx)) _ hw' φ
  have hv' := hψ (ContinuousMap.ofClass v)
  have hg' := hψ ((-2:ℝ) • g)
  have hy' := hψ ((-2:ℝ) • y)
  simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_ofClass] at hg' hy' hv'
  unfold c
  rw [hep, hg', hy', show (fun z => v z * ψ z) = (fun z => ψ z * v z) from
    funext fun z => mul_comm _ _, hv']
  simp only [f, q, Function.comp_apply, mul_comm (φ _) (-2 * _)]

end MAKH.CTW
