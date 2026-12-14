module

public import MAKH.UnitaryMetric
public import MAKH.OrbitTransportODE
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


theorem connection_cont_on (p : M) :
    ContinuousOn (localConnection E p) (extChartAt I₀ p).source := by
  let e := trivializationAt E (TangentSpace I₀) p
  have := (leviCivitaConnection I₀ M).contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I₀ : M → Type _) I₀ := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ E (TangentSpace I₀ : M → Type _) I₀)
  have hΓ : ContMDiffOn I₀ 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ (localConnection E p) e.baseSet :=
    contMDiffOn_christoffelMap (n:=∞) (Module.finBasis ℝ E)
      ((leviCivitaConnection I₀ M).isCovariantDerivativeOn (s := e.baseSet))
  exact hΓ.continuousOn.mono fun _ hx => by simpa [e] using hx

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {s : Set ℝ} {x : M} {h : ℝ → TangentSpace 𝓘(ℝ,E) x}
local notation "γ" => maximalGeodesic 𝓘(ℝ,E) M x

/-- A uniform chart radius, with chart centre allowed to differ from the base point. -/
theorem family_chart :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : M, ∃ p : M, ∀ v : TangentSpace I₀ x, ‖v‖ < ρ →
      ∀ t ∈ Icc (0:ℝ) 1, maximalGeodesic I₀ M x v t ∈ (extChartAt I₀ p).source := by
  have ho (p : M) : IsOpen (extChartAt I₀ p).source := by
    simpa [mfld_simps] using (chartAt E p).open_source
  obtain ⟨ρ,hρ,hh⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho
    (fun q _ => mem_iUnion.mpr ⟨q,mem_extChartAt_source q⟩)
  refine ⟨ρ,hρ,?_⟩
  intro x
  obtain ⟨p,hp⟩ := hh x (mem_univ _)
  refine ⟨p,?_⟩
  intro v hv t ht
  apply hp
  rw [mem_ball,dist_comm,← riemannianExp_smul]
  refine (dist_riemannianExp_le (I:=I₀) x _).trans_lt ?_
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv

theorem radial_contMDiff (x : M) :
    ContMDiff 𝓘(ℝ,TangentSpace I₀ x) I₀ ∞ (riemannianExp I₀ M x) := by
  intro v
  apply contMDiffAt_riemannianExp
  rw [expDomain_eq_univ_of_completeSpace]
  exact mem_univ _

theorem radial_cont (hh : ContinuousOn h s) :
    ContinuousOn (fun z : ℝ × ℝ => γ (h z.1) z.2) (s ×ˢ Icc 0 1) := by
  have ha : ContinuousOn (fun z : ℝ × ℝ => z.2 • h z.1) (s ×ˢ Icc 0 1) :=
    continuous_snd.continuousOn.smul (hh.comp continuous_fst.continuousOn (fun _ hz => hz.1))
  simpa only [Function.comp_def,riemannianExp_smul] using
    (radial_contMDiff x).continuous.comp_continuousOn ha

theorem radial_md (x : M) (v : TangentSpace I₀ x) :
    MDifferentiable 𝓘(ℝ) I₀ (maximalGeodesic I₀ M x v) := by
  have hd : ContDiff ℝ ∞ (fun t : ℝ => t • v) := by fun_prop
  simpa only [Function.comp_def,riemannianExp_smul] using
    ((radial_contMDiff x).comp hd.contMDiff).mdifferentiable (by simp)

/-- The time derivative in any common chart is jointly continuous even
when the initial velocity is only continuous in the orbit parameter. -/
theorem radial_in_chart (hh : ContinuousOn h s) (p : M)
    (hc : ∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1, γ (h z) t ∈ (extChartAt I₀ p).source) :
    ContinuousOn (fun z : ℝ × ℝ => deriv (extChartAt I₀ p ∘ γ (h z.1)) z.2)
      (s ×ˢ Icc 0 1) := by
  let F := extChartAt I₀ p ∘ riemannianExp I₀ M x
  let b := fun z : ℝ × ℝ => z.2 • h z.1
  have ha : ContinuousOn (fun z : ℝ × ℝ => h z.1) (s ×ˢ Icc 0 1) :=
    hh.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hb : ContinuousOn b (s ×ˢ Icc 0 1) := continuous_snd.continuousOn.smul ha
  have hf (z : ℝ × ℝ) (hz : z ∈ s ×ˢ Icc 0 1) : ContDiffAt ℝ ∞ F (b z) := by
    have ht : riemannianExp I₀ M x (b z) ∈ (chartAt E p).source := by
      simpa [b,riemannianExp_smul,mfld_simps] using hc z.1 hz.1 z.2 hz.2
    exact ((contMDiffAt_extChartAt' (I:=I₀) ht).comp (b z)
      (radial_contMDiff x (b z))).contDiffAt
  have hF : ContinuousOn (fun z => fderiv ℝ F (b z)) (s ×ˢ Icc 0 1) :=
    fun z hz => ((hf z hz).continuousAt_fderiv (by simp)).comp_continuousWithinAt (hb z hz)
  refine (hF.clm_apply ha).congr ?_
  intro z hz
  have hd : HasDerivAt (fun t : ℝ => t • h z.1) (h z.1) z.2 := by
    simpa using (hasDerivAt_id' z.2).smul_const (h z.1)
  have he : extChartAt I₀ p ∘ γ (h z.1) = F ∘ (fun t : ℝ => t • h z.1) := by
    ext t; simp [F,riemannianExp_smul]
  dsimp only
  rw [he]
  exact (((hf z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2 hd).deriv

end MAKH.Orbit


