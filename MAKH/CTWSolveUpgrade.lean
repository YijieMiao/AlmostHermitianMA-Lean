module

public import MAKH.CTWSolveH1
public import Mathlib.Tactic.LinearCombination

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

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Classical surjectivity from the Green identity for the realization
`c L = Δ + b` and regularity of existing weak solutions. No existence,
uniqueness, inverse estimate, or differentiability of a solution operator
is required in either analytic hypothesis. -/
theorem surjective_of_regularity (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y)
    (hev : Function.Injective ev)
    (U : X → SobolevH1 I₀ M) (b : SobolevH1 I₀ M →L[ℝ] Lp ℝ 2 μ₀)
    (hval : ∀ x, toLp (U x) = ContinuousMap.toLp 2 μ₀ ℝ (ev (ι x)))
    {c s : ℝ} (hc : 0 < c) (hs : 1 + ‖b‖^2 ≤ c*s)
    (hgreen : ∀ x, WeakShift b 0 (ContinuousMap.toLp 2 μ₀ ℝ ((-c) • ev (L x))) (U x))
    (hreg : ∀ u y, WeakShift b (c*s) (ContinuousMap.toLp 2 μ₀ ℝ (ev y)) u →
      ∃ x, U x = u) :
    Function.Surjective (L - s • ι : X →L[ℝ] Y) := by
  intro y
  let f := ContinuousMap.toLp 2 μ₀ ℝ (ev ((-c) • y))
  obtain ⟨u,hu⟩ := (weak_shift toLp b hs ((innerSL ℝ f).comp toLp)).exists
  have hw : WeakShift b (c*s) f u := (weakShift_iff ..).mpr hu
  obtain ⟨x,rfl⟩ := hreg _ _ hw
  have h : WeakShift b (c*s)
      (ContinuousMap.toLp 2 μ₀ ℝ (ev ((-c) • (L x - s • ι x)))) (U x) := by
    rw [weakShift_iff]
    intro v
    have h₀ := (weakShift_iff ..).mp (hgreen x) v
    rw [shiftForm_apply] at h₀ ⊢
    simp only [hval,map_smul,map_sub,inner_sub_left,real_inner_smul_left] at h₀ ⊢
    linear_combination h₀
  have hh := hev (forcing_unique h hw)
  exact ⟨x,smul_right_injective Y (neg_ne_zero.mpr hc.ne') hh⟩

end MAKH.CTW
