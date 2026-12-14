module

public import MAKH.ProfileRadial
public import MAKH.ProfilePoincare
public import MAKH.ProfileLine

@[expose] public section

/-! Quantitative end of §3.4 on the actual interval with density 1/2.
The constants V, W bound the speed divided by r and the Hilbert-Schmidt
standard deviation divided by Lε. They are independent of p, L and r. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Real InnerProductSpace
namespace MAKH.Profile

def lineConstant (V W : ℝ) := 4*V*W + 4*V*W/√(1/3)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {h : ℝ → E}
  {U : E → ℝ} {G : E → E} {ℓ : E} {ρ K V W B p L r ε : ℝ}

theorem interval_from_variance (b : OrthonormalBasis ι ℝ E) {S : ℝ → E →L[ℝ] E}
    (hp : 1 ≤ p) (hL : 0 < L) (hr : 0 < r) (hB : 0 ≤ B)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hc : ∀ z ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ 1 h z)
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv h z‖ ≤ V*r)
    (hS : MemLp S 2 intervalLaw)
    (hgap : 2 * ‖∫ z, S z ∂intervalLaw‖ ≤ p*L*(1+B))
    (hODE : ∀ z ∈ Icc (-1:ℝ) 1, (p*L*(1+B)) • deriv h z - S z (deriv h z) =
      (p*L*B) • coeff intervalLaw id h)
    (hvar : √(∫ z, ∑ i, ‖(S z - ∫ y, S y ∂intervalLaw) (b i)‖^2 ∂intervalLaw) ≤ W*L*ε) :
    ∀ z ∈ Icc (-1:ℝ) 1, ‖h z - z • coeff intervalLaw id h‖ ≤ lineConstant V W*r*ε := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  obtain ⟨v,_,_,hv⟩ := line_derivative b hp0 hL hB hS hgap
    (intervalLaw_bound.mono fun z hz ↦ hd z (abs_le.mp hz))
    (intervalLaw_bound.mono fun z hz ↦ hODE z (abs_le.mp hz)) hvar
  have hcoef : 2 / (p*L*(1+B)) * (V*r) * (W*L*ε) ≤ 2*V*W*r*ε := by
    have hden : L ≤ p*L*(1+B) := by
      calc
        L = 1*L*1 := by ring
        _ ≤ _ := by gcongr; linarith
    calc
      _ ≤ 2/L * (V*r) * (W*L*ε) := by gcongr
      _ = _ := by field_simp
  obtain ⟨_,ha,_⟩ := interval_almost_line hc hm
    (show 0 ≤ 2*V*W*r*ε by positivity) (hv.trans (pow_le_pow_left₀ (by positivity) hcoef 2))
  intro z hz
  apply (ha z hz).trans
  unfold lineConstant
  exact le_of_eq (by ring)

private theorem interval_continuous_int {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hc : ContinuousOn f (Icc (-1:ℝ) 1)) : Integrable f intervalLaw :=
  (hc.integrableOn_Icc (μ := volume)).smul_measure (by simp)

theorem scale_bound_from_variance (b : OrthonormalBasis ι ℝ E)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hL : 0 < L) (hr : 0 < r)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hm : (∫ z, h z ∂intervalLaw) = 0) (hs : cost intervalLaw id B h = r^2)
    (hD : (∫ z, U (h z) ∂intervalLaw) - U 0 = L*r^2)
    (hDU : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt U (innerSL ℝ (G v)) v)
    (hg : ∀ u v, ‖u‖ ≤ ρ → ‖v‖ ≤ ρ → ‖G u - G v‖ ≤ K*L * ‖u - v‖)
    (hb : ∀ z ∈ Icc (-1:ℝ) 1, ‖h z‖ ≤ ρ)
    (he : ∀ z ∈ Icc (-1:ℝ) 1,
      G (h z) = ℓ + (p*L) • ((1+B) • h z - B • (z • coeff intervalLaw id h)))
    (hc : ∀ z ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ 1 h z)
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, ‖deriv h z‖ ≤ V*r)
    (hS : ∀ z ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ 1 G (h z))
    (hgap : ∀ z ∈ Icc (-1:ℝ) 1, 2*‖fderiv ℝ G (h z)‖ ≤ p*L*(1+B))
    (hODE : ∀ z ∈ Icc (-1:ℝ) 1, (p*L*(1+B)) • deriv h z - fderiv ℝ G (h z) (deriv h z) =
      (p*L*B) • coeff intervalLaw id h)
    (hvar : √(∫ z, ∑ i, ‖(fderiv ℝ G (h z) - ∫ y, fderiv ℝ G (h y) ∂intervalLaw)
      (b i)‖^2 ∂intervalLaw) ≤ W*L*ε) :
    2 - p ≤ 2 * radialConstant B K V (lineConstant V W) * ε := by
  let S := fun z ↦ fderiv ℝ G (h z)
  have hch : ContinuousOn h (Icc (-1:ℝ) 1) :=
    fun z hz ↦ (hc z hz).continuousAt.continuousWithinAt
  have hcs : ContinuousOn S (Icc (-1:ℝ) 1) :=
    fun z hz ↦ (((hS z hz).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (hc z hz).continuousAt).continuousWithinAt
  have hmg : 2*‖∫ z, S z ∂intervalLaw‖ ≤ p*L*(1+B) :=
    mean_gap (M := p*L*(1+B)/2) (intervalLaw_bound.mono fun z hz ↦ by
      have ht := hgap z (abs_le.mp hz)
      unfold S
      linarith) (by linarith)
  have hsl : MemLp S 2 intervalLaw :=
    (memLp_two_iff_integrable_sq_norm (interval_continuous_int hcs).aestronglyMeasurable).mpr
      (interval_continuous_int (hcs.norm.pow 2))
  have hl := interval_from_variance b hp hL hr hB hV hW hε hm hc hd hsl hmg hODE hvar
  have hh : MemLp h 2 intervalLaw :=
    (memLp_two_iff_integrable_sq_norm (interval_continuous_int hch).aestronglyMeasurable).mpr
      (interval_continuous_int (hch.norm.pow 2))
  have hi : Integrable (fun z ↦ U (h z)) intervalLaw :=
    interval_continuous_int fun z hz ↦ ((hDU (h z) (hb z hz)).continuousAt.comp
      (hc z hz).continuousAt).continuousWithinAt
  exact radial_estimate (lt_of_lt_of_le one_pos hp) hp' hL hr hB hK hV
    (by unfold lineConstant; positivity) hε hε' hh hm hi hs hD hDU hg hb he
    (fun z hz ↦ (hc z hz).differentiableAt_one) hd hl

end MAKH.Profile
