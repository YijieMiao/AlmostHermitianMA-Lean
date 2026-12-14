module

public import MAKH.GeoPathChi
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

@[expose] public section

noncomputable section
open Bundle Set Filter Topology TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace MAKH.CTW
open AH Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
theorem center_compatible (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫_ℝ)
    (x : M) (X Y : TangentSpace I₀ x) :
    atCenter ωg x X (inFrame J x (chartAt E x x) Y) = ⟪X,Y⟫_ℝ := by
  let p := extChartAt I₀ x x
  let z := (extChartAt I₀ x).symm p
  change ωg z (chartTangent x p X) (chartTangent x p (inFrame J x p Y)) = _
  erw [frame_intertwines J x (mem_extChartAt_target x),hm]
  have he (V : TangentSpace I₀ x) : chartTangent x p V = V := by
    have h := symmL_trivializationAt_self (I:=I₀) x V
    rw [TangentBundle.symmL_trivializationAt (mem_chart_source E x),
      mfderivWithin_of_mem_nhds (by simp [mfld_simps])] at h
    exact h
  have aux (q : M) (v w : TangentSpace I₀ q) (hq : q = x) (hv : v = X) (hw : w = Y) :
      inner ℝ v w = inner ℝ X Y := by
    subst q
    subst v
    subst w
    rfl
  exact aux _ _ _ (extChartAt_to_inv x) (he X) (he Y)

/-- The smooth positive form itself supplies the adapted metric used for
the Sobolev construction. P is fixed before changing the Riemannian
bundle, so the change introduces no extra restriction on the conclusion. -/
theorem with_positive_metric (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) {P : Prop}
    (h : ∀ [_g : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
       [_hc : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x)]
       [_hs : IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)],
       IsPositiveForm J ωg →
       (∀ (p : M) (V W : TangentSpace I₀ p),
         atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) → P) : P := by
  let q := GeoPath.chiMetric hJ hw
  let g : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) := ⟨q.toRiemannianMetric⟩
  have hc : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨q.inner,q.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  have hs : IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨q.inner,q.contMDiff,fun _ _ _ ↦ rfl⟩
  have hω : IsPositiveForm J ωg := hw
  have hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y :=
    fun _ _ _ ↦ rfl
  exact @h g hc hs hω (center_compatible hm)

end MAKH.CTW
