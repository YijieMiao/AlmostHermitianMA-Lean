module

public import MAKH.AbpTheorem
public import MAKH.TwoPointVolumeIdentity
public import MAKH.CTWEnergyRellich

@[expose] public section
noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The actual Riemannian volume has the positive continuous local
densities required in (2.3). This is a measure identity on every compact
subpatch, not only an equivalence of null sets. -/
theorem volume_positive :
    PositiveChartDensity (finBasis ℝ E).addHaar dV := by
  intro p
  let e := chartAt E p
  let ρ := fun y : E => chartVolumeDensity (I:=I₀) p (e.symm y)
  have hc : ContinuousOn ρ e.target := by
    have : IsManifold I₀ (0 + 1) M := by simpa using (inferInstance : IsManifold I₀ 1 M)
    have : IsContMDiffRiemannianBundle I₀ 0 E (fun x : M => TangentSpace I₀ x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    refine (contMDiffOn_chartVolumeDensity (I:=I₀) (n:=0) p).continuousOn.comp
      e.continuousOn_symm ?_
    intro y hy
    simpa only [TangentBundle.trivializationAt_baseSet] using e.map_target hy
  refine ⟨ρ,hc,?_,?_⟩
  · intro y hy
    exact chartVolumeDensity_pos p (by simpa only [TangentBundle.trivializationAt_baseSet] using e.map_target hy)
  intro s hs hsub
  let P := e.source ∩ e ⁻¹' s
  have hP : P = e.symm '' s := by
    ext x
    constructor
    · exact fun h => ⟨e x,h.2,e.left_inv h.1⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨e.map_target (hsub hy),by rw [mem_preimage,e.right_inv (hsub hy)]; exact hy⟩
  have hPm : MeasurableSet P :=
    (show IsCompact P by rw [hP]; exact hs.image_of_continuousOn (e.continuousOn_symm.mono hsub)).measurableSet
  have he : AEMeasurable e.symm ((finBasis ℝ E).addHaar.restrict s) :=
    (e.continuousOn_symm.mono hsub).aemeasurable hs.measurableSet
  ext t ht
  have hts : t ∩ P ⊆ e.source := fun _ h => h.2.1
  have hi : e '' (t ∩ P) = e.symm ⁻¹' t ∩ s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by rw [mem_preimage,e.left_inv hx.2.1]; exact hx.1,hx.2.2⟩
    intro hy
    exact ⟨e.symm y,⟨hy.1,hP.symm ▸ mem_image_of_mem _ hy.2⟩,e.right_inv (hsub hy.2)⟩
  rw [Measure.map_apply_of_aemeasurable (he.mono_ac (withDensity_absolutelyContinuous _ _)) ht,
    withDensity_apply',Measure.restrict_restrict' hs.measurableSet,Measure.restrict_apply ht,
    riemannianVolume_apply_of_subset (I:=I₀) hts,chartRiemannianVolume_apply p (ht.inter hPm),
    extChartAt_source, inter_eq_left.mpr hts]
  simpa only [ρ,e,mfld_simps] using congrArg
    (fun B : Set E => ∫⁻ y in B, ENNReal.ofReal (ρ y) ∂(finBasis ℝ E).addHaar) hi.symm

variable [ConnectedSpace M]

/-- The estimate of MA (2.3), for independent right hand sides and the
Riemannian volume of the chosen metric. -/
theorem estimate_2_3_riemannian (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ v : C(M,ℝ)) (F G : M → ℝ) (b c : ℝ),
      solution n hw hχ φ F b → solution n hw hχ v G c →
      (∀ y, |F y| ≤ K) → (∀ y, |G y| ≤ K) →
      ‖φ-v‖ ^ (2*n+1) ≤ C * ∫ y, |φ y-v y| ∂dV :=
  estimate_2_3 (finBasis ℝ E).addHaar hd hJ hw hχ volume_positive K

end MAKH.Abp
