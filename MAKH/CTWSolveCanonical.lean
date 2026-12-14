module

public import MAKH.CTWSolveContinuous
public import MAKH.CTWSolveUpgrade

@[expose] public section

noncomputable section

open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace MAKH.CTW

open SobolevH1 AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

/-- A single weak realization of the canonical volume linearization.
The first conclusion checks its action on every smooth function.
The second solves the shifted problem for all L² data in H¹. -/
theorem canonical_H1 (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀,
      (∀ (u : C^∞⟮I₀, M; ℝ⟯) (f : C(M,ℝ)), Canonical n hw u f →
        WeakShift b 0 (ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • f)) (ofSmooth u)) ∧
      ∀ s : ℝ, 1 + ‖b‖^2 ≤ 2*s → ∀ f : Lp ℝ 2 μ₀,
        ∃! u, WeakShift b (2*s) ((-2 : ℝ) • f) u := by
  obtain ⟨W,hW,hdW⟩ := continuous_trace_drift hd hJ hw hg
  obtain ⟨b,hb,hsol⟩ := solve_H1 W hW
  refine ⟨b,?_,fun s hs f => hsol _ hs _⟩
  intro u f hc φ
  have hu := u.contMDiff.of_le (m:=2) (by simp)
  let g : C(M,ℝ) := ⟨fun p => -laplaceBeltrami I₀ u p,(continuous_laplaceBeltrami hu).neg⟩
  have he : ContinuousMap.toLp 2 μ₀ ℝ ((-2 : ℝ) • f) =
      ContinuousMap.toLp 2 μ₀ ℝ g - b (ofSmooth u) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ₀ ((-2 : ℝ) • f),
      Lp.coeFn_sub (ContinuousMap.toLp 2 μ₀ ℝ g) (b (ofSmooth u)),
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ₀ g,hb u] with p h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.sub_apply,h₃,h₄]
    change (-2:ℝ) * f p = -laplaceBeltrami I₀ u p - _
    linarith [hdW _ _ hu hc p]
  rw [zero_mul,add_zero,he,inner_sub_left]
  congr 1
  rw [← dirichletForm_ofSmooth_right,dirichletForm_comm,dirichletForm_ofSmooth_right,
    toLp_ofSmooth,ContinuousMap.inner_toLp]
  simp only [conj_trivial]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ₀ (φ : C(M,ℝ))] with p hp
  rw [hp]
  rfl

end MAKH.CTW
