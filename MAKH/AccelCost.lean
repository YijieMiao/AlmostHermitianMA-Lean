module
public import MAKH.AccelGaugeJet
public import MAKH.AccelEuler

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace MAKH.Accel
open MAKH.Profile MAKH.Paired
local notation "S₀" => MAKH.Paired.segment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {h H : ℝ → V} {L : ℝ → V →L[ℝ] V}

theorem tilted_mean (hh : ContinuousOn h S₀) (hH : ContinuousOn H S₀)
    (hh₀ : (∫ z,h z ∂intervalLaw) = 0) (hH₀ : (∫ z,H z ∂intervalLaw) = 0)
    (A D : V →L[ℝ] V) :
    let Y := fun z => tilt A (h z) (H z)
    let J := fun z => extra A D (h z) (H z)
    ContinuousOn Y S₀ ∧ (∫ z,Y z ∂intervalLaw) = 0 ∧
      ContinuousOn J S₀ ∧ (∫ z,J z ∂intervalLaw) = 0 := by
  intro Y J
  have ha : ContinuousOn (fun z => A (h z)) S₀ := A.continuous.comp_continuousOn hh
  have hb : ContinuousOn (fun z => A (H z)) S₀ := A.continuous.comp_continuousOn hH
  have hd : ContinuousOn (fun z => D (h z)) S₀ := D.continuous.comp_continuousOn hh
  refine ⟨hH.add ha,?_,hd.add (continuousOn_const.smul hb),?_⟩
  · unfold Y tilt
    rw [integral_add (law_int hH) (law_int ha), A.integral_comp_comm (law_int hh),
      hH₀,hh₀,map_zero,add_zero]
  · unfold J extra
    have hi : Integrable (fun z => (2:ℝ) • A (H z)) intervalLaw := (law_int hb).smul (2:ℝ)
    rw [integral_add (law_int hd) hi,integral_smul,
      A.integral_comp_comm (law_int hH),D.integral_comp_comm (law_int hh),
      hh₀,hH₀,map_zero,map_zero,smul_zero,add_zero]

set_option maxHeartbeats 900000 in
/-- In isometric coordinates the first-order cost is unchanged and
the change of its second-order part equals a first variation. -/
theorem tilted_cost (hh : ContinuousOn h S₀) (hH : ContinuousOn H S₀)
    (hc : ContDiffAt ℝ ∞ L 0) (h0 : L 0 = ContinuousLinearMap.id ℝ _)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, ‖L t v‖ = ‖v‖) (B : ℝ) :
    let A := deriv L 0
    let D := deriv (deriv L) 0
    let Y := fun z => tilt A (h z) (H z)
    let J := fun z => extra A D (h z) (H z)
    pair B h Y = pair B h H ∧
      cost intervalLaw id B Y + pair B h J = cost intervalLaw id B H := by
  intro A D Y J
  obtain ⟨hA,hsk,hD⟩ := orthogonal_jet hc h0 hi
  let f := fun z => A (h z)
  let g := fun z => A (H z)
  let d := fun z => D (h z)
  have hf : ContinuousOn f S₀ := A.continuous.comp_continuousOn hh
  have hg : ContinuousOn g S₀ := A.continuous.comp_continuousOn hH
  have hd : ContinuousOn d S₀ := D.continuous.comp_continuousOn hh
  have hY : Y = shift H f 1 := by ext; simp [Y,shift,tilt,f]
  have hJ : J = shift d g 2 := rfl
  have h1 : pair B h f = 0 := by
    unfold f
    rw [pair_map hh A (u:=0) (by intro v;rw [zero_mul];exact hA v),zero_mul]
  have h2 : pair B h g = -pair B H f := by
    unfold g f
    rw [pair,pair,coeff_map hH,coeff_map hh]
    have he (x y : V) : ⟪x,A y⟫ = -⟪y,A x⟫ := hsk x y
    rw [he]
    simp_rw [fun z => he (h z) (H z)]
    rw [integral_neg];ring
  have h3 : pair B h d = -cost intervalLaw id B f := by
    rw [← pair_self hf]
    unfold d f
    rw [pair,pair,coeff_map hh,coeff_map hh]
    have he (x : V) : ⟪x,D x⟫ = -‖A x‖^2 := hD x
    simp only [he,real_inner_self_eq_norm_sq]
    rw [integral_neg];ring
  rw [hY,hJ,pair_shift hh hH hf,pair_shift hh hd hg,cost_shift hH hf,h1,h2,h3]
  constructor <;> ring

end MAKH.Accel
