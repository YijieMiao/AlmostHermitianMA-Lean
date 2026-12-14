module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The quantitative last step of the real Hessian estimate

The radius may be decreased after all earlier upper bounds on it have
been imposed. The lower bound on the maximizing scale is chosen after
the error constant and before any individual solution.
-/

@[expose] public section
open Filter Topology Set
open scoped Real
namespace MAKH.Manuscript

/-- Lemma 4.3. Shrink a previously admissible radius to control both
the error and the exponential factor on the entire cost interval. -/
theorem hessian_radius_window {Ω I : ℝ → ℝ} {B ρ₀ : ℝ} (hB : 0 ≤ B)
    (hρ₀ : 0 < ρ₀) (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (hI : Tendsto I (𝓝[>] 0) (𝓝 0)) :
    ∃ ρ ∈ Ioc 0 ρ₀, ∀ t ∈ Ioc 0 (√(1+B)*ρ),
      Ω t + t ≤ 1 ∧ 2/3 ≤ Real.exp (-I t) := by
  have ht : Tendsto (fun t => Ω t + t) (𝓝[>] 0) (𝓝 0) := by
    simpa using hΩ.add (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have he : Tendsto (fun t => Real.exp (-I t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hI.neg.rexp
  obtain ⟨δ,hδ,hl⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and
     (he.eventually (lt_mem_nhds (show (2:ℝ)/3 < 1 by norm_num))))
  have hs : 0 < √(1+B) := by positivity
  refine ⟨min ρ₀ (δ/√(1+B)), ⟨lt_min hρ₀ (div_pos hδ hs), min_le_left _ _⟩, ?_⟩
  intro t ht'
  have hle : √(1+B)*min ρ₀ (δ/√(1+B)) ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hs).mp (min_le_right _ _)
  obtain ⟨h₁,h₂⟩ := hl (show t ∈ Ioc 0 δ from ⟨ht'.1,ht'.2.trans hle⟩)
  exact ⟨h₁.le,h₂.le⟩

/-- Section 4.6, Step 3. The bound on P(h) puts the maximizing
radius in the interval fixed in Lemma 4.3, including its right endpoint. -/
theorem peak_radius_small {Ω I : ℝ → ℝ} {B ρ r : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hwindow : ∀ t ∈ Ioc 0 (√(1+B)*ρ), Ω t + t ≤ 1 ∧ 2/3 ≤ Real.exp (-I t))
    (hr : 0 < r) (hcost : r^2 ≤ (1+B)*ρ^2) :
    √(Ω r+r) ≤ 1 ∧ 2/3 ≤ Real.exp (-I r) := by
  have hu : r ≤ √(1+B)*ρ := by
    rw [← Real.sqrt_sq hr.le]
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+B)]
    exact hcost
  obtain ⟨hε,he⟩ := hwindow r ⟨hr,hu⟩
  exact ⟨by simpa using Real.sqrt_le_sqrt hε,he⟩

/-- Section 4.6, Steps 4 and 5. The hypothesis on a large peak supplies
the maximizing data and the scale inequality from the averaged remainder,
conditional only on ε ≤ 1. The proof recovers both the scale exclusion and the
factor 3 from m > K/2 and exp(-I(r)) ≥ 2/3. -/
theorem uniform_peak_bound {Ω I θ : ℝ → ℝ} {B ρ r₀ w C₁ C_R K₀ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hr₀ : 0 < r₀) (hw : 0 < w) (hC : 0 ≤ C_R)
    (hwindow : ∀ t ∈ Ioc 0 (√(1+B)*ρ), Ω t + t ≤ 1 ∧ 2/3 ≤ Real.exp (-I t))
    (hθ : ∀ t ∈ Ioo 0 (r₀/2), 0 < θ t) (ho : (fun t => √(Ω t+t)) =o[𝓝[>] 0] θ) :
    ∃ rbar ∈ Ioo 0 (r₀/2), (∀ t ∈ Ioo 0 rbar, 2*C_R*√(Ω t+t) < θ t) ∧
      ∀ K : ℝ, (K₀ ≤ K → ∃ m W r L : ℝ,
        K/2 < m ∧ w ≤ W ∧ 0 < r ∧ r^2 ≤ (1+B)*ρ^2 ∧
        L = m*W*Real.exp (-I r) ∧ L*r ≤ C₁ ∧
        (√(Ω r+r) ≤ 1 → θ r ≤ 2*C_R*√(Ω r+r))) →
      K ≤ max 1 (max K₀ (3*C₁/(w*rbar))) := by
  have hc : 0 < 2*C_R+1 := by positivity
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r₀/2 ∧ 2*C_R*√(Ω t+t) < θ t := by
    filter_upwards [Asymptotics.isLittleO_iff.mp ho (inv_pos.mpr hc),
      self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr₀))]
      with t ht hp hs
    have hpos := hθ t ⟨hp,hs⟩
    simp only [Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg (Real.sqrt_nonneg _)] at ht
    refine ⟨hs,?_⟩
    rcases (Real.sqrt_nonneg (Ω t+t)).eq_or_lt with hz|hz
    · rw [← hz,mul_zero]
      exact hpos
    · linarith only [(le_inv_mul_iff₀ hc).mp ht,hz]
  obtain ⟨rbar,hbar,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  have hgap (t : ℝ) (ht : t ∈ Ioo 0 rbar) : 2*C_R*√(Ω t+t) < θ t :=
    (hs (show t ∈ Ioc 0 rbar from ⟨ht.1,ht.2.le⟩)).2
  refine ⟨rbar,⟨hbar,(hs (right_mem_Ioc.mpr hbar)).1⟩,hgap,?_⟩
  intro K hpeak
  rcases le_or_gt K 1 with h|hK
  · exact h.trans (le_max_left _ _)
  rcases le_or_gt K K₀ with h|hlarge
  · exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨m,W,r,L,hm,hW,hr,hsq,hL,hg,hscale⟩ := hpeak hlarge.le
  obtain ⟨hε,he⟩ := peak_radius_small hB hρ hwindow hr hsq
  have hK' : 0 < K := zero_lt_one.trans hK
  have hlow : K*w ≤ 3*L := by
    have hmW : K/2*w ≤ m*W :=
      mul_le_mul hm.le hW hw.le ((half_pos hK').trans hm).le
    rw [hL]
    linarith only [hmW,mul_le_mul_of_nonneg_left he
      (mul_pos ((half_pos hK').trans hm) (hw.trans_le hW)).le]
  have hl : rbar ≤ r := le_of_not_gt fun h => (hgap r ⟨hr,h⟩).not_ge (hscale hε)
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  apply (le_div_iff₀ (mul_pos hw hbar)).mpr
  linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hK' hw).le,
    mul_le_mul_of_nonneg_right hlow hr.le,hg]

end MAKH.Manuscript
