module
public import MAKH.AccelCost
public import MAKH.PairedSlice

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace MAKH.Accel
open MAKH.Profile MAKH.Paired
local notation "S₀" => MAKH.Paired.segment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {h H : ℝ → V} {G : ℝ → V →L[ℝ] V} {ρ B m p q r L : ℝ}
  {u w : V → ℝ} {ψ : ℝ → ℝ} {U : V × V → ℝ}

set_option maxHeartbeats 1600000 in
/-- Gauge invariance of the complete second variation at a maximum.
The contribution of G'' disappears by vertical stationarity, with no
assumption on its size. -/
theorem transfer_quadratic (hd : Data m ρ B r p q L u w U ψ h)
    (hmax : Maximizes m ρ B u w U ψ h)
    (hH : ContinuousOn H S₀) (hH₀ : (∫ z,H z ∂intervalLaw) = 0)
    (hc : ContDiffAt ℝ ∞ G 0) (h0 : G 0 = ContinuousLinearMap.id ℝ _)
    (hi : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v, ‖G t v‖ = ‖v‖) (X : V) :
    let A := deriv G 0
    let D := deriv (deriv G) 0
    let Y := fun z => tilt A (h z) (H z)
    let J := fun z => extra A D (h z) (H z)
    let R := fun z => endpointB U h X Y z + fderiv ℝ U (0,h z) (0,J z)
    ContinuousOn Y S₀ ∧ (∫ z,Y z ∂intervalLaw) = 0 ∧ ContinuousOn R S₀ ∧
    0 ≤ Q B r p q L u w U h X Y ∧
    Q B r p q L u w U h X Y =
      L*r^2 * (fderiv ℝ (fderiv ℝ w) 0 X X + weightForm B r p q (fderiv ℝ w 0 X) h H) +
      fderiv ℝ (fderiv ℝ u) 0 X X - ∫ z,R z ∂intervalLaw := by
  intro A D Y J R
  have hd' := hd
  obtain ⟨hρ,hh,hb,hm,hr,_,_,_,hU,_⟩ := hd'
  obtain ⟨hY,hY₀,hJ,hJ₀⟩ := tilted_mean hh hH hm hH₀ A D
  have ht (z : ℝ) (hz : z ∈ S₀) : ContDiffAt ℝ 2 U (0,h z) :=
    hU _ (by simpa using hρ) _ ((hb z hz).trans_lt (half_lt_self hρ))
  have hv : ContinuousOn (endpointB U h X Y) S₀ := endpoint_cont hh ht X X hY hY
  have hj : ContinuousOn (fun z => fderiv ℝ U (0,h z) (0,J z)) S₀ := by
    have hf : ContinuousOn (fun z => fderiv ℝ U (0,h z)) S₀ := fun z hz =>
      ((ht z hz).continuousAt_fderiv (by decide)).comp_continuousWithinAt
        (f:=fun t => ((0:V),h t)) ((continuousOn_const.prodMk hh) z hz)
    exact hf.clm_apply (continuousOn_const.prodMk hJ)
  refine ⟨hY,hY₀,hv.add hj,Q_nonneg hd hmax X hY hY₀,?_⟩
  have he := vertical_first hd hmax hJ hJ₀
  obtain ⟨hs,hcost⟩ := tilted_cost hh hH hc h0 hi B
  change pair B h Y = pair B h H at hs
  change cost intervalLaw id B Y + pair B h J = cost intervalLaw id B H at hcost
  change (∫ z, fderiv ℝ U (0,h z) (0,J z) ∂intervalLaw) = L*p*pair B h J at he
  unfold Q R weightForm speed
  rw [integral_add (law_int hv) (law_int hj),he,hs,← hcost]
  field_simp
  ring

end MAKH.Accel
