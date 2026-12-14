module

public import MAKH.Dyadic
public import MAKH.Smoothing

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace MAKH
open Envelope

/-- A smooth Dini majorant on the positive half-line, with little-o
margin at zero. No continuity of the input is needed. -/
theorem dini_majorant {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hm : MonotoneOn ρ (Ioc 0 R)) (hl : ∀ r ∈ Ioc 0 R, √r ≤ ρ r)
    (hi : IntegrableOn (fun t => ρ t / t) (Ioc 0 R)) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧
      (∀ r, 0 < r → 0 < θ r) ∧ IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      ρ =o[𝓝[>] 0] θ ∧ Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ t in 𝓝[>] 0, √t ≤ θ t) := by
  let a := fun n => ρ (scale R n)
  have hp : ∀ t ∈ Ioc 0 R, 0 < ρ t :=
    fun t ht => (Real.sqrt_pos.mpr ht.1).trans_le (hl t ht)
  have hh : ∀ i, scale R i ∈ Ioc 0 R :=
    fun i => ⟨scale_pos hR _, by simpa [scale] using scale_anti hR (Nat.zero_le i)⟩
  have ha : ∀ i, 0 < a i := fun i => hp _ (hh i)
  have ham : Antitone a :=
    fun i j hij => hm (hh j) (hh i) (scale_anti hR hij)
  have has : Summable a :=
    (dini_iff_summable_geometric hR (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      hm (fun t ht => (hp _ ht).le)).mp hi
  obtain ⟨b, hb, hbm, hbs, hu⟩ := amplify ha ham has
  have hpos {t : ℝ} (ht : 0 < t) := smooth_pos hR hb hbm hbs ht
  have hmo := smooth_mono hR hbm hbs
  have hlo : ρ =o[𝓝[>] 0] smooth R b := by
    refine Asymptotics.isLittleO_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hu ε⁻¹)
    apply (nhdsGT_basis (0:ℝ)).eventually_iff.mpr
    refine ⟨scale R N,scale_pos hR N,?_⟩
    intro t ht
    have htR := ht.2.le.trans (hh N).2
    obtain ⟨n, h1, h2⟩ := slice hR ht.1 htR
    have hNn : N ≤ n := by
      by_contra! h
      exact ht.2.not_ge ((scale_anti hR h).trans h1)
    have hbn : b n ≤ smooth R b t :=
      (smooth_at_scale hR hbm hbs n).symm.le.trans (hmo h1)
    rw [Real.norm_of_nonneg (hp t ⟨ht.1, htR⟩).le, Real.norm_of_nonneg (hpos ht.1).le]
    exact (hm ⟨ht.1,htR⟩ (hh n) h2).trans ((inv_mul_le_iff₀ he).mp
      ((hN n hNn).trans hbn))
  refine ⟨smooth R b, smooth_regular hR hbm hbs, hmo, fun _ => hpos, ?_, hlo,
    smooth_deriv_limit hR hbm hbs, ?_⟩
  · refine (dini_iff_summable_geometric (half_pos hR) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) (hmo.monotoneOn _) (fun t _ => smooth_nn hbm R t)).mpr ?_
    refine hbs.congr fun i => ?_
    rw [show R / 2 * (1 / 2 : ℝ)^i = scale R (i+1) by rw [scale_succ]; unfold scale; ring]
    exact (smooth_at_scale hR hbm hbs i).symm
  · filter_upwards [hlo.def (by norm_num : (0:ℝ)<1), self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with t ht hp' hu'
    rw [one_mul,Real.norm_of_nonneg (hp _ ⟨hp',hu'.le⟩).le,
      Real.norm_of_nonneg (hpos hp').le] at ht
    exact (hl _ ⟨hp',hu'.le⟩).trans ht

end MAKH
