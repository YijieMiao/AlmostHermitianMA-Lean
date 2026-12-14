module
public import MAKH.AccelJet

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Γ : E → E →L[ℝ] E →L[ℝ] E} {c v h : ℝ → E}

def data (c v h : ℝ → E) (s : ℝ) : E × E := (c s,v s+s • h s)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 750000
/-- Covariantly parallel fields in a moving chart give the exact two-jet. -/
theorem path_jet (hg : ContDiffAt ℝ ∞ Γ (c 0))
    (hc : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ c s)
    (ha : HasDerivAt (deriv c) (-Γ (c 0) (deriv c 0) (deriv c 0)) 0)
    (hv : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt v (-Γ (c s) (v s) (deriv c s)) s)
    (hh : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt h (-Γ (c s) (h s) (deriv c s)) s) :
    let w := data c v h
    (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ w s) ∧
    HasDerivAt w (first Γ (c 0) (v 0) (deriv c 0) (h 0)) 0 ∧
    HasDerivAt (deriv w) (second Γ (c 0) (v 0) (deriv c 0) (h 0)) 0 := by
  intro w
  let d := fun s => v s+s • h s
  have hw : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt w
      (deriv c s, h s - Γ (c s) (d s) (deriv c s)) s := by
    filter_upwards [hc,hv,hh] with s h1 h2 h3
    have hd := h2.add ((hasDerivAt_id' s).smul h3)
    have he : -Γ (c s) (v s) (deriv c s) +
        (s • -Γ (c s) (h s) (deriv c s) + (1:ℝ) • h s) =
        h s - Γ (c s) (d s) (deriv c s) := by
      simp only [d,map_add,map_smul,add_apply,smul_apply,one_smul,smul_neg]
      abel
    exact h1.hasDerivAt.prodMk (he ▸ hd)
  have hd : HasDerivAt d (h 0 - Γ (c 0) (v 0) (deriv c 0)) 0 := by
    have hh0 := hv.self_of_nhds.add ((hasDerivAt_id' (0:ℝ)).smul hh.self_of_nhds)
    simp only [zero_smul,one_smul,zero_add] at hh0
    rw [sub_eq_neg_add];exact hh0
  have hco := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    hc.self_of_nhds.hasDerivAt
  have hacc := hh.self_of_nhds.sub ((hco.clm_apply hd).clm_apply ha)
  have he : d 0 = v 0 := by simp [d]
  simp only [he,Function.comp_apply] at hacc
  refine ⟨hw.mono (fun _ h => h.differentiableAt), ?_, ?_⟩
  · exact hc.self_of_nhds.hasDerivAt.prodMk hd
  · exact (ha.prodMk hacc).congr_of_eventuallyEq (hw.mono fun _ h => h.deriv)

end MAKH.Accel
