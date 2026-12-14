module

public import MAKH.CTWSolveDrift
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section

noncomputable section

open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace MAKH.CTW

open SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

/-- The distributional equation tested against every smooth scalar function.
The Laplacian on the test function is div grad. Only one weak derivative of
the unknown occurs in the drift. -/
def WeakShift (b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀) (s : ℝ)
    (f : Lp ℝ 2 μ₀) (u : SobolevH1 I₀ M) : Prop :=
  ∀ φ : C^∞⟮I₀, M; ℝ⟯, (∫ p, toLp u p * -laplaceBeltrami I₀ φ p ∂μ₀) +
    s * ⟪toLp u,toLp (ofSmooth φ)⟫_ℝ - ⟪b u,toLp (ofSmooth φ)⟫_ℝ =
      ⟪f,toLp (ofSmooth φ)⟫_ℝ

theorem weakShift_iff (b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀) (s : ℝ)
    (f : Lp ℝ 2 μ₀) (u : SobolevH1 I₀ M) :
    WeakShift b s f u ↔ ∀ v, shiftForm toLp b s u v = ⟪f,toLp v⟫_ℝ := by
  have h (φ : C^∞⟮I₀, M; ℝ⟯) : shiftForm toLp b s u (ofSmooth φ) =
      (∫ p, toLp u p * -laplaceBeltrami I₀ φ p ∂μ₀) +
      s * ⟪toLp u,toLp (ofSmooth φ)⟫_ℝ - ⟪b u,toLp (ofSmooth φ)⟫_ℝ := by
    rw [shiftForm_apply, ← dirichletForm_ofSmooth_right, dirichletForm_apply]
    ring
  constructor
  · intro hw v
    refine SobolevH1.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) (fun φ => ?_)
    rw [h]
    exact hw φ
  intro hv φ
  rw [← h]
  exact hv _

/-- On any compact closed Riemannian manifold the drifted negative-shift
equation has a unique H¹ solution for every L² right hand side. -/
theorem solve_H1 (W : ∀ x : M, TangentSpace I₀ x)
    (hW : Continuous fun x => (⟨x,W x⟩ : TangentBundle I₀ M)) :
    ∃ b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀,
      (∀ u : C^∞⟮I₀, M; ℝ⟯, b (ofSmooth u) =ᵐ[μ₀]
        fun p => ⟪mgradient I₀ u p,W p⟫_ℝ) ∧
      ∀ s : ℝ, 1 + ‖b‖^2 ≤ s → ∀ f : Lp ℝ 2 μ₀, ∃! u, WeakShift b s f u := by
  obtain ⟨b,hb⟩ := drift_extension W hW
  refine ⟨b,hb,fun s hs f => ?_⟩
  simp only [weakShift_iff]
  exact weak_shift toLp b hs ((innerSL ℝ f).comp toLp)

/-- A continuous forcing is determined by the weak equation. -/
theorem forcing_unique {b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀} {s : ℝ}
    {u : SobolevH1 I₀ M} {f g : C(M,ℝ)}
    (hf : WeakShift b s (ContinuousMap.toLp 2 μ₀ ℝ f) u)
    (hg : WeakShift b s (ContinuousMap.toLp 2 μ₀ ℝ g) u) :
    f = g := by
  have h : (f - g : C(M,ℝ)) =ᵐ[μ₀] fun _ => 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I₀
      (f-g : C(M,ℝ)).continuous.locallyIntegrable ?_
    intro v hv _
    let φ : C^∞⟮I₀, M; ℝ⟯ := ⟨v,hv⟩
    have he : ⟪ContinuousMap.toLp 2 μ₀ ℝ (f-g),toLp (ofSmooth φ)⟫_ℝ = 0 := by
      rw [map_sub,inner_sub_left, ← hf φ, ← hg φ,sub_self]
    rw [toLp_ofSmooth, ContinuousMap.inner_toLp] at he
    simp only [conj_trivial] at he
    exact he
  exact sub_eq_zero.mp (ContinuousMap.ext fun p =>
    congrFun (Measure.eq_of_ae_eq h (f-g : C(M,ℝ)).continuous continuous_const) p)

end MAKH.CTW
