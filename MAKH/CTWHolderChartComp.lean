module

public import MAKH.CTWHolderChartOps

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff NNReal
namespace MAKH.CTW
open MAKH.AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ℝ≥0}

set_option maxHeartbeats 450000 in
/-- The compact convex set need not be mapped to a convex set.
Use the full second-order chain rule, including the first-derivative
term due to the nonlinearity of the coordinate change. -/
theorem holder_chart_comp {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hα : 0 < α) (hα' : α ≤ 1) {φ : E → E} {f : E → ℝ} {L : ℝ≥0}
    (hφ : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f (φ x))
    (hh : HolderOnWith L α (fderiv ℝ (fderiv ℝ f)) (φ '' K)) :
    ∃ C, HolderOnWith C α (fderiv ℝ (fderiv ℝ (f ∘ φ))) K := by
  have hφ₁ := HolderChart.smooth (A:=fderiv ℝ φ) hc hv hα'
    (fun x hx => (hφ x hx).fderiv_right (m:=1) (by simp))
  have hφ₂ := HolderChart.smooth (A:=fderiv ℝ (fderiv ℝ φ)) hc hv hα'
    (fun x hx => ((hφ x hx).fderiv_right (m:=∞) (by simp)).fderiv_right (m:=1) (by simp))
  have hDf := HolderChart.smooth (A:=fderiv ℝ f ∘ φ) hc hv hα'
    (fun x hx => ((hf x hx).fderiv_right (m:=1) (by norm_num)).comp x ((hφ x hx).of_le (by simp)))
  let B := fderiv ℝ (fderiv ℝ f) ∘ φ
  have hφ' : ContDiffOn ℝ ∞ φ K := fun x hx => (hφ x hx).contDiffWithinAt
  obtain ⟨P,hP⟩ := hφ'.exists_lipschitzOnWith (by simp) hv hc
  have hb : HolderOnWith (L * P ^ (α:ℝ)) α B K := by
    simpa only [mul_one,B] using hh.comp hP.holderOnWith (mapsTo_image φ K)
  let T := ContinuousLinearMap.compL ℝ E E ℝ
  have ha := HolderChart.comp hc hα (HolderChart.clm T.flip hφ₁)
    (HolderChart.comp hc hα (A:=B) ⟨_,hb⟩ hφ₁)
  have hd := HolderChart.comp hc hα (HolderChart.clm T hDf) hφ₂
  obtain ⟨C,hC⟩ := HolderChart.add hc hα ha hd
  have he (x) (hx : x ∈ K) : fderiv ℝ (fderiv ℝ (f ∘ φ)) x =
      (T.flip (fderiv ℝ φ x)).comp ((B x).comp (fderiv ℝ φ x)) +
        (T (fderiv ℝ f (φ x))).comp (fderiv ℝ (fderiv ℝ φ) x) := by
    ext v w
    exact TauCeti.fderiv_fderiv_comp_apply (hf x hx) ((hφ x hx).of_le (by simp)) v w
  refine ⟨C,HolderOnWith.of_dist_le ?_⟩
  intro x hx y hy
  rw [he x hx,he y hy]
  exact hC.dist_le hx hy

end MAKH.CTW
