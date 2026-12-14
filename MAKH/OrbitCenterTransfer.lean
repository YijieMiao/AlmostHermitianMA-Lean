module

public import MAKH.OrbitCenterMixed

@[expose] public section
noncomputable section

open Filter Topology Set Metric ContinuousLinearMap
open scoped ContDiff
namespace MAKH.OrbitCenter
open Profile

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

theorem d2_linear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : W →L[ℝ] V) {f : V → ℝ} {x : W}
    (hf : ContDiffAt ℝ 2 f (T x)) (v w : W) :
    Jet.d2 (f ∘ T) x v w = Jet.d2 f (T x) (T v) (T w) := by
  have he : fderiv ℝ (f ∘ T) =ᶠ[𝓝 x] fun z => (fderiv ℝ f (T z)).comp T := by
    filter_upwards [T.continuous.continuousAt.eventually (hf.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z T.hasFDerivAt).fderiv
  let J := (ContinuousLinearMap.compL ℝ W V ℝ).flip T
  have hd := J.hasFDerivAt.comp x
    (((hf.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp x T.hasFDerivAt)
  rw [Jet.d2,he.fderiv_eq]
  change fderiv ℝ (J ∘ (fderiv ℝ f ∘ T)) x v w = _
  rw [hd.fderiv]
  rfl

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ρ δ K G A : ℝ} {F : V × V → V} {u : W → ℝ} {U : W × W → ℝ}

theorem mixed_transfer (e : V ≃ₗᵢ[ℝ] W) (hf : RegularChange F δ K)
    (hu : ContDiff ℝ ∞ u) (hU : ∀ v : W, ContDiffAt ℝ ∞ U (0,v))
    (he : ∀ z : V × V, ‖z‖ < δ → U (e z.1,e z.2) = u (e (F z)))
    (hd : ρ ≤ δ) (hg : ‖fderiv ℝ u 0‖ ≤ G) (hh : ∀ v, ‖v‖ < ρ → ‖Jet.d2 u v‖ ≤ A)
    (X : W) (hX : ‖X‖ = 1) :
    ∃ g : W →L[ℝ] ℝ, ∀ v : W, ‖v‖ < ρ → ∀ Y : W,
      |Jet.d2 U (0,v) (X,-X) (0,Y) - g Y| ≤ (2*A + G)*K*‖v‖*‖Y‖ := by
  refine ⟨(Jet.d2 U 0 (X,-X)).comp (inr ℝ W W),?_⟩
  intro v hv Y
  let T := (e : V →L[ℝ] W)
  let P := (T.comp (fst ℝ V V)).prod (T.comp (snd ℝ V V))
  let a := e.symm X
  let b := e.symm Y
  have hc (w : W) (hw : ‖w‖ < ρ) :
      Jet.d2 ((u ∘ e) ∘ F) (0,e.symm w) (a,-a) (0,b) = Jet.d2 U (0,w) (X,-X) (0,Y) := by
    have hP : P (0,e.symm w) = (0,w) := by simp [P,T]
    have h₁ : P (a,-a) = (X,-X) := by simp [P,T,a]
    have h₂ : P (0,b) = (0,Y) := by simp [P,T,b]
    have he' : (u ∘ e) ∘ F =ᶠ[𝓝 (0,e.symm w)] U ∘ P := by
      have hs : ‖((0:V),e.symm w)‖ < δ := by simpa using hw.trans_le hd
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hs)] with z hz
      exact (he z hz).symm
    have hsm : ContDiffAt ℝ 2 U (P (0,e.symm w)) := hP.symm ▸ (hU w).of_le (by simp)
    rw [show Jet.d2 ((u ∘ e) ∘ F) (0,e.symm w) = Jet.d2 (U ∘ P) (0,e.symm w) from
      (he'.fderiv (𝕜:=ℝ)).fderiv_eq,d2_linear P hsm,hP,h₁,h₂]
  have hl : RegularChange F ρ K := ⟨fun w hw => hf.1 w (hw.trans_le hd),
    fun z hz => hf.2 z (hz.trans_le hd)⟩
  have hg' : ‖fderiv ℝ (u ∘ e) 0‖ ≤ G := by rw [(frame_bounds e hu 0).1,map_zero];exact hg
  have hh' (y : V) (hy : ‖y‖ < ρ) : ‖Jet.d2 (u ∘ e) y‖ ≤ A :=
    (frame_bounds e hu y).2.trans_le (hh _ (by simpa using hy))
  have h := mixed_change (u:=u ∘ e) hl (hu.comp e.toContinuousLinearEquiv.contDiff) hg' hh'
    (v:=e.symm v) (by simpa using hv) (X:=a) (by simpa [a] using hX) b
  have hz := hc 0 (by simpa using (norm_nonneg v).trans_lt hv)
  rw [map_zero] at hz
  change Jet.d2 ((u ∘ e) ∘ F) 0 (a,-a) (0,b) = Jet.d2 U 0 (X,-X) (0,Y) at hz
  rw [hc v hv,hz,LinearIsometryEquiv.norm_map,show ‖b‖ = ‖Y‖ from e.symm.norm_map _] at h
  exact h

end MAKH.OrbitCenter
