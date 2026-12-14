module

public import MAKH.SectionTwoOrientation

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter MeasureTheory Module
open MAKH.AH MAKH.Intrinsic MAKH.ExteriorForms MAKH.Abp
open _root_.Riemannian.Tensor
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.KahlerMass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 780000

omit [FiniteDimensional ℝ E] in
private theorem eval_reindex {i k m : ℕ} (hi : i = m) (hk : i = k) (v : Fin m → E)
    (w : ExteriorAlgebra ℝ (Module.Dual ℝ E)) :
    wedgeEval (fun j : Fin i => v ((finCongr hi) j)) w =
      wedgeEval (fun j : Fin k => v ((finCongr (hk.symm.trans hi)) j)) w := by
  subst k
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ}

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The geometric integral in Stokes' theorem agrees with the measure
from the manuscript, including both orientation and the factorial. -/
theorem weighted_volume (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {f : M → ℝ} (hf : Continuous f) (hf' : ∀ x, 0 ≤ f x) :
    integralTopForm (orientation hd hj hw) (fun x => f x • ((back hw).wedgePow n).1 x) =
      ∫ x, f x ∂topVolume (E:=E) n := by
  have : NeZero (2*n) := ⟨by omega⟩
  let b := (finBasis ℝ E).reindex (finCongr hd)
  let φ : RoughForm I₀ M ℝ (2*n) := fun x => f x • ((back hw).wedgePow n).1 x
  have hφ : IsSmoothForm I₀ 0 φ :=
    (((back hw).wedgePow n).isSmoothForm.of_le (by simp)).fun_smul (contMDiff_zero_iff.mpr hf)
  have hint := hφ.integrableTopForm (isClosed_tsupport _).isCompact b
  obtain ⟨l,hl⟩ := (orientation hd hj hw).exists_lift
  have hpos (x : M) (c : Module.Basis (Fin (2*n)) ℝ (TangentSpace I₀ x))
      (ho : c.orientation = l.orientationAt x) : 0 ≤ φ x c := by
    have h : c.orientation = (orientation hd hj hw).orientationAt x := by
      rw [← hl,TauCeti.Manifold.Orientation.orientationAt_mk]
      exact ho
    exact mul_nonneg (hf' x) (oriented hd hj hw x c h).le
  obtain ⟨m,a,u,_,hu,hcov⟩ := exists_finite_precompact_chart_cover (I := I₀)
    (isCompact_univ (X:=M))
  have hpiece (i : Fin m) : MeasurableSet (disjointed u i) := by
    rw [disjointed_apply,Finset.sup_set_eq_biUnion]
    exact (hu i).1.measurableSet.diff (isOpen_biUnion fun j _ => (hu j).1).measurableSet
  have hc : (⋃ i, disjointed u i) = univ := by
    rw [iUnion_disjointed]
    exact Set.eq_univ_of_univ_subset hcov
  have hi : Integrable f (topVolume (E:=E) n) := by
    have : IsFiniteMeasure (topVolume (E:=E) (M:=M) n) := topVolume_finite
    rw [← integrableOn_univ]
    exact hf.continuousOn.integrableOn_compact isCompact_univ
  have hs : (∫ x, f x ∂topVolume (E:=E) n) =
      ∑ i, ∫ x in disjointed u i, f x ∂topVolume (E:=E) n := by
    simpa only [hc,setIntegral_univ] using integral_iUnion_fintype hpiece (disjoint_disjointed _)
      (fun _ => hi.integrableOn)
  rw [← hl,integralTopForm_eq_sum_disjointed_chart_integrals l φ hint b a u (fun i => (hu i).1)
    (fun i => (hu i).2.1) ((subset_univ _).trans hcov),hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : disjointed u i ⊆ (extChartAt I₀ (a i)).source :=
    (disjointed_le u i).trans (hu i).2.1
  have hsub' : disjointed u i ⊆ (chartAt E (a i)).source := by
    rwa [extChartAt_source] at hsub
  have hb : b.addHaar = (finBasis ℝ E).addHaar := Module.Basis.addHaar_reindex _ _
  rw [← integral_const_mul,hb,topVolume_chart hd hj hw hg hsub' (hpiece i)]
  refine integral_congr_ae ?_
  have hm : MeasurableSet ((extChartAt I₀ (a i)) '' disjointed u i) := by
    rw [disjointed_apply,Finset.sup_set_eq_biUnion]
    exact ((hu i).1.isChartMeasurable.diff (isOpen_biUnion fun j _ => (hu j).1).isChartMeasurable
      ).image_extChartAt (a i) (Set.sdiff_subset.trans (hu i).2.1)
  filter_upwards [ae_restrict_mem hm] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [(extChartAt I₀ (a i)).left_inv (hsub hx),signed_form_absolute l φ hpos b (hsub hx),
    topForm_coeff hd hw f (a i) x (hsub hx),abs_mul,abs_of_nonneg (hf' x),mul_comm]
  exact congrArg (fun t : ℝ => |t| * f x) (eval_reindex hd.symm (two_mul n)
    (fun j => chartLocalFrame (I:=I₀) (a i) j x) _)

/-- Writing χ = ωg, equality of the two top-form masses is equivalent
to the exact probability normalization from MA §1. -/
theorem balanced_iff [Nonempty M] (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {F : M → ℝ} (hf : Continuous F) :
    Balanced hd hj hw F ↔ (∫ x, Real.exp (F x) ∂volumeLaw (E:=E) n) = 1 := by
  have hv := weighted_volume hd hn hj hw hg (f:=fun _ => 1) continuous_const
    (fun _ => zero_le_one)
  simp only [one_smul,integral_const,smul_eq_mul,mul_one] at hv
  change integralTopForm (orientation hd hj hw) ((back hw).wedgePow n).1 =
    totalVolume (E:=E) (M:=M) n at hv
  rw [Balanced,mass,weighted_volume hd hn hj hw hg hf.rexp (fun _ => (Real.exp_pos _).le),
    hv,volumeLaw_integral,inv_mul_eq_div,div_eq_iff (totalVolume_pos (E:=E) (M:=M) (n:=n)).ne',one_mul]

end MAKH.KahlerMass
