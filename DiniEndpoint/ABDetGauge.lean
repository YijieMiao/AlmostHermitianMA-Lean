module

public import DiniEndpoint.ABDetCurve
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A smooth orthonormalization of complex Gram matrices near the identity.
It is constructed by locally inverting the squaring map. -/

@[expose] public section
noncomputable section
open Matrix Set Module Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
namespace MAKH.AB
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem local_square_root (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ g : Matrix ι ι ℂ → Matrix ι ι ℂ, ContDiffAt ℝ ω g 1 ∧ g 1 = 1 ∧
      ∀ᶠ A in 𝓝 (1:Matrix ι ι ℂ), A.IsHermitian → IsUnit (g A) ∧ (g A).IsHermitian ∧
        g A * g A = A := by
  let M := Matrix ι ι ℂ
  let F : M → M := fun x => (2:ℝ)⁻¹ • (x*x+1)
  let L := ContinuousLinearEquiv.refl ℝ M
  have hF : ContDiffAt ℝ ω F 1 := by
    unfold F
    exact ((contDiffAt_id.mul contDiffAt_id).add contDiffAt_const).const_smul _
  have hL : HasFDerivAt F (L : M →L[ℝ] M) 1 := by
    have h := hasFDerivAt_id (𝕜:=ℝ) (1:M)
    have h' := ((h.mul' h).add_const (1:M)).const_smul ((2:ℝ)⁻¹)
    convert h' using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro X
    change X = (2:ℝ)⁻¹ • (1*X + X*1)
    rw [one_mul,mul_one,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]
  have h₀ : F 1 = 1 := by
    unfold F
    rw [one_mul,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let g : M → M := hF.localInverse hL hn
  have hg : ContDiffAt ℝ ω g 1 := h₀ ▸ hF.to_localInverse hL hn
  have hg1 : g 1 = 1 := by
    simpa only [h₀] using (show g (F 1) = 1 from hF.localInverse_apply_image hL hn)
  have hr : ∀ᶠ y in 𝓝 (1:M), F (g y) = y := by
    simpa only [h₀] using (show ∀ᶠ y in 𝓝 (F 1), F (g y) = y from
      (hF.hasStrictFDerivAt hL hn).eventually_right_inverse)
  have hl : ∀ᶠ x in 𝓝 (1:M), g (F x) = x :=
    (hF.hasStrictFDerivAt hL hn).eventually_left_inverse
  let T : M → M := fun A => g ((2:ℝ)⁻¹ • (A+1))
  have h1 : (2:ℝ)⁻¹ • ((1:M)+1) = 1 := by
    rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num)]
  have hT : ContDiffAt ℝ ω T 1 := by
    have hc : ContDiffAt ℝ ω (fun A : M => (2:ℝ)⁻¹ • (A+1)) 1 :=
      (contDiffAt_id.add contDiffAt_const).const_smul _
    exact (show ContDiffAt ℝ ω g ((2:ℝ)⁻¹ • ((1:M)+1)) by rwa [h1]).comp 1 hc
  have hT1 : T 1 = 1 := by unfold T; rw [h1,hg1]
  refine ⟨T,hT,hT1,?_⟩
  have hR : Tendsto (fun A : M => (2:ℝ)⁻¹ • (A+1)) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun A : M => (2:ℝ)⁻¹ • (A+1)) := by fun_prop
    simpa only [h1] using hc.tendsto (1:M)
  have hS : Tendsto (fun A => star (T A)) (𝓝 1) (𝓝 1) := by
    simpa only [hT1,star_one] using hT.continuousAt.tendsto.star
  have hu : ∀ᶠ A in 𝓝 (1:M), IsUnit (T A) := hT.continuousAt.eventually
    (Units.isOpen.mem_nhds (show IsUnit (T 1) by rw [hT1]; exact isUnit_one))
  filter_upwards [hR.eventually hr,hS.eventually hl,hu] with A h₁ h₂ h₃ hA
  have he : T A*T A = A := by
    change (2:ℝ)⁻¹ • (T A*T A+1) = (2:ℝ)⁻¹ • (A+1) at h₁
    exact add_right_cancel ((smul_right_injective M (by norm_num : (2:ℝ)⁻¹ ≠ 0)) h₁)
  refine ⟨h₃,?_,he⟩
  change star (T A) = T A
  change g ((2:ℝ)⁻¹ • (star (T A)*star (T A)+1)) = star (T A) at h₂
  rw [← star_mul,he,show star A = A from hA] at h₂
  exact h₂.symm

theorem local_orthonormalizer (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ W : Matrix ι ι ℂ → Matrix ι ι ℂ, ContDiffAt ℝ ω W 1 ∧ W 1 = 1 ∧
      ∀ᶠ A in 𝓝 (1:Matrix ι ι ℂ), A.IsHermitian → IsUnit (W A) ∧ star (W A) * A * W A = 1 := by
  obtain ⟨g,hg,h1,he⟩ := local_square_root ι
  have hi : ContDiffAt ℝ ω Ring.inverse (g 1) := by
    rw [h1]
    exact contDiffAt_ringInverse ℝ (1 : (Matrix ι ι ℂ)ˣ)
  refine ⟨Ring.inverse ∘ g,hi.comp 1 hg,by simp [h1],?_⟩
  filter_upwards [he] with A hA hh
  obtain ⟨hu,hs,heq⟩ := hA hh
  simp only [Function.comp_apply]
  refine ⟨Ring.isUnit_iff_mul_inverse_cancel.mpr ?_,?_⟩
  · rw [Ring.inverse_inverse hu, Ring.inverse_mul_cancel _ hu]
  · rw [← Ring.inverse_star,show star (g A) = g A from hs]
    nth_rw 2 [← heq]
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hu,one_mul,Ring.mul_inverse_cancel _ hu]

end MAKH.AB
