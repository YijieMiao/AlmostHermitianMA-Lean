module

public import MAKH.CTWRellichCover
public import MAKH.CTWEnergyRellich
public import TauCeti.Analysis.Sobolev.W1p.LocalCompactness

@[expose] public section
noncomputable section

open Bundle Set Filter Topology MeasureTheory TopologicalSpace
open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.CTW
open SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Rellich compactness for the actual completion of the smooth scalar
functions on a closed manifold. The Euclidean charts need only have
relatively compact smaller domains, with no boundary regularity assumption. -/
theorem rellich_toLp :
    IsCompactOperator (SobolevH1.toLp (I:=I₀) (M:=M)) := by
  have ex (p : M) : ∃ (U : Opens M) (V : Opens F₀) (C : ℝ)
      (R : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 (volume.restrict (V : Set F₀))),
      p ∈ U ∧ 0 < C ∧ IsCompactOperator R ∧
      ∀ w, (∫ x in (U : Set M), ‖toLp w x‖^2 ∂μ₀) ≤ C * ‖R w‖^2 := by
    obtain ⟨L,_,_⟩ := exists_equiv_map_addHaar_eq_smul_volume (I:=I₀) p
    obtain ⟨Ω,hp,ht,T,_,hT⟩ := exists_continuousLinearMap_w1p_extChartAt (I:=I₀) p L
    obtain ⟨U,V,C,hU,hV,hv,hC,h⟩ := local_rellich_comparison p L Ω hp ht
    have hsub : (V : Set F₀) ⊆ Ω := subset_closure.trans hv
    have hVO : V ≤ Ω := SetLike.coe_subset_coe.mp hsub
    let R := (W1p.valueL (mu:=volume) (Omega:=V) (p:=2)).comp (W1p.restrictL hVO)
    have hR : IsCompactOperator R :=
      W1p.isCompactOperator_valueL_restrictL (mu:=volume) (p:=2) hV hv
    refine ⟨U,V,C,R.comp T,hU,hC,hR.comp_clm T,?_⟩
    intro w
    apply h (toLp w) (R (T w))
    rw [show R (T w) = W1p.value (W1p.restrictL hVO (T w)) from W1p.valueL_apply _]
    exact (W1p.value_restrictL_ae hVO (T w)).trans
      (ae_restrict_of_ae_restrict_of_subset hsub (hT w))
  choose U V C R hU hC hc h using ex
  exact rellich_cover (Z:=fun p => Lp ℝ 2 (volume.restrict (V p : Set F₀)))
    toLp R C hC hc U hU h

end MAKH.CTW
