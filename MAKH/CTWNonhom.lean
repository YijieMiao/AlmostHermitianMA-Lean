module

public import MAKH.CTWRecover
public import MAKH.CTWRellich
public import MAKH.CTWLocalEnergy
public import MAKH.CTWUnshift
public import MAKH.CTWSolveLaw
public import MAKH.CTWSmoothCanon

@[expose] public section
noncomputable section
open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.CTW
open SobolevH1 AH
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

/-- The original smooth nonhomogeneous problem with one additive constant,
for the metric induced by the positive background. -/
theorem nonhom_of_metric (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ)
    (y : C(M,ℝ)) (hy : ContMDiff I₀ 𝓘(ℝ) ∞ y) :
    ∃ (v : C^∞⟮I₀,M; ℝ⟯) (c : ℝ), Canonical n hw v (fun p => y p + c) := by
  exact nonhom_by_energy hd hJ hw hg (rellich_toLp (E:=E) (M:=M))
    (chart_energy hd hJ hw 0) y hy

end MAKH.CTW
