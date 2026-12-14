module

public import MAKH.OrbitCenterFrame

@[expose] public section
noncomputable section

open Filter Topology Set Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace MAKH.OrbitCenter

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ K G A : ℝ} {F : V × V → V} {u : V → ℝ}

/-- Mixed derivatives of the logarithm of the moving endpoint in a
smooth orthonormal frame. No vanishing of the mixed jet is required. -/
def RegularChange (F : V × V → V) (ρ K : ℝ) : Prop :=
  (∀ v, ‖v‖ < ρ → F (0,v) = v ∧ F (v,0) = v) ∧
  ∀ z, ‖z‖ < ρ → ContDiffAt ℝ ∞ F z ∧
    ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K ∧
    ‖fderiv ℝ (fderiv ℝ F) z - fderiv ℝ (fderiv ℝ F) 0‖ ≤ K*‖z‖

theorem axes (hf : RegularChange F ρ K) {v : V} (hv : ‖v‖ < ρ) (X W : V) :
    fderiv ℝ F (0,v) (0,W) = W ∧ fderiv ℝ F 0 (X,-X) = 0 := by
  have hρ : 0 < ρ := (norm_nonneg v).trans_lt hv
  have hi (a : V) (ha : ‖a‖ < ρ) (w : V) : fderiv ℝ F (0,a) (0,w) = w := by
    let i := inr ℝ V V
    have he : F ∘ i =ᶠ[𝓝 a] id := by
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds ha)] with t ht
      exact (hf.1 t ht).1
    have hd := (hf.2 (0,a) (by simpa using ha)).1.differentiableAt (by simp)
    have he' := (hd.hasFDerivAt.comp a i.hasFDerivAt).congr_of_eventuallyEq he.symm
    exact DFunLike.congr_fun (he'.unique (hasFDerivAt_id (𝕜:=ℝ) a)) w
  let i := inl ℝ V V
  have he : F ∘ i =ᶠ[𝓝 0] id := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds
      (by simpa using hρ : ‖(0:V)‖ < ρ))] with t ht
    exact (hf.1 t ht).2
  have hd : DifferentiableAt ℝ F (i 0) := (hf.2 ((0,0) : V × V) (by simpa using hρ)).1.differentiableAt (by simp)
  have he' := (hd.hasFDerivAt.comp 0 i.hasFDerivAt).congr_of_eventuallyEq he.symm
  have h₁ : fderiv ℝ F 0 (X,0) = X :=
    DFunLike.congr_fun (he'.unique (hasFDerivAt_id (𝕜:=ℝ) _)) X
  have h₂ : fderiv ℝ F 0 (0,-X) = -X := hi 0 (by simpa using hρ) _
  refine ⟨hi _ hv _,?_⟩
  rw [show (X,-X) = (X,(0:V)) + (0,-X) by simp,map_add,h₁,h₂,add_neg_cancel]

theorem change_bounds (hf : RegularChange F ρ K) {v : V} (hv : ‖v‖ < ρ) :
    ‖fderiv ℝ F (0,v) - fderiv ℝ F 0‖ ≤ K*‖v‖ ∧
    ‖fderiv ℝ (fderiv ℝ F) (0,v) - fderiv ℝ (fderiv ℝ F) 0‖ ≤ K*‖v‖ := by
  let S := ball (0 : V × V) ρ
  have h₀ : (0 : V × V) ∈ S := mem_ball_self ((norm_nonneg _).trans_lt hv)
  have h₁ : ((0:V),v) ∈ S := by simpa [S,mem_ball] using hv
  have hc : Convex ℝ S := convex_ball _ _
  have h (a) (ha : a ∈ S) := hf.2 a (mem_ball_zero_iff.mp ha)
  have h' (a) (ha : a ∈ S) := (h a ha).1.fderiv_right (m:=∞) (by simp)
  constructor
  · simpa using hc.norm_image_sub_le_of_norm_fderiv_le
      (fun a ha => (h' a ha).differentiableAt (by simp)) (fun a ha => (h a ha).2.1) h₀ h₁
  · simpa using (h _ h₁).2.2

theorem mixed_chain {z : V × V} (hf : ContDiffAt ℝ ∞ F z)
    (hu : ContDiff ℝ ∞ u) (X W : V × V) :
    Jet.d2 (u ∘ F) z X W =
      fderiv ℝ u (F z) (fderiv ℝ (fderiv ℝ F) z X W) +
      Jet.d2 u (F z) (fderiv ℝ F z X) (fderiv ℝ F z W) := by
  have dF := hf.differentiableAt (by simp)
  have ddu := (hu.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (F z)
  have ddF := (hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have he : fderiv ℝ (u ∘ F) =ᶠ[𝓝 z]
      (fun t => ((fderiv ℝ u ∘ F) t).comp (fderiv ℝ F t)) := by
    filter_upwards [(hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with t ht
    exact fderiv_comp t (hu.differentiable (by simp) _) ht.differentiableAt_one
  unfold Jet.d2
  rw [he.fderiv_eq,fderiv_clm_comp (ddu.comp z dF) ddF,fderiv_comp z ddu dF]
  simp [add_comm]

/-- In a moving orthonormal frame the mixed jet at zero need not vanish.
Subtracting it costs nothing in integration against a mean-zero field. -/
theorem mixed_change (hf : RegularChange F ρ K) (hu : ContDiff ℝ ∞ u)
    (hg : ‖fderiv ℝ u 0‖ ≤ G) (hh : ∀ v, ‖v‖ < ρ → ‖Jet.d2 u v‖ ≤ A)
    {v : V} (hv : ‖v‖ < ρ) {X : V} (hX : ‖X‖ = 1) (W : V) :
    |Jet.d2 (u ∘ F) (0,v) (X,-X) (0,W) - Jet.d2 (u ∘ F) 0 (X,-X) (0,W)| ≤
      (2*A + G)*K*‖v‖*‖W‖ := by
  have hρ := (norm_nonneg _).trans_lt hv
  have h₀ : ‖(0:V)‖ < ρ := by simpa using hρ
  have hf₀ := hf.2 0 (by simpa using hρ)
  have hf₁ := hf.2 (0,v) (by simpa using hv)
  have hk := (fderiv ℝ (fderiv ℝ F) (0,v)).opNorm_nonneg.trans hf₁.2.1
  have ha := (Jet.d2 u v).opNorm_nonneg.trans (hh v hv)
  have hG := (fderiv ℝ u 0).opNorm_nonneg.trans hg
  have hb : ‖fderiv ℝ u v - fderiv ℝ u 0‖ ≤ A*‖v‖ := by
    have hd := (hu.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
    simpa using (convex_ball (0:V) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd x) (fun x hx => hh x (mem_ball_zero_iff.mp hx)) (mem_ball_self hρ)
        (mem_ball_zero_iff.mpr hv)
  have he := axes hf hv X W
  have hs : F 0 = 0 := (hf.1 0 h₀).1
  rw [mixed_chain hf₁.1 hu,mixed_chain hf₀.1 hu,he.1,he.2,hs,(hf.1 v hv).1,
    map_zero,zero_apply,add_zero]
  let D := fderiv ℝ (fderiv ℝ F)
  let P : V × V := (X,-X)
  let Q : V × V := (0,W)
  have hP : ‖P‖ = 1 := by simp [P,Prod.norm_def,hX]
  have hQ : ‖Q‖ = ‖W‖ := by simp [Q]
  obtain ⟨hd,hd'⟩ := change_bounds hf hv
  have ha₁ : ‖fderiv ℝ F (0,v) P‖ ≤ K*‖v‖ := by
    have h := ((fderiv ℝ F (0,v) - fderiv ℝ F 0).le_opNorm P).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    rwa [_root_.sub_apply,show fderiv ℝ F 0 P = 0 from he.2,sub_zero,hP,mul_one] at h
  have ha₂ : ‖D (0,v) P Q‖ ≤ K*‖W‖ := by
    have h := ((D (0,v)).le_opNorm₂ P Q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf₁.2.1 (norm_nonneg _)) (norm_nonneg _))
    rwa [hP,mul_one,hQ] at h
  have ha₃ : ‖(D (0,v) - D 0) P Q‖ ≤ K*‖v‖*‖W‖ := by
    have h := ((D (0,v) - D 0).le_opNorm₂ P Q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd' (norm_nonneg _)) (norm_nonneg _))
    rwa [hP,mul_one,hQ] at h
  have h₁ := ((fderiv ℝ u v - fderiv ℝ u 0).le_opNorm (D (0,v) P Q)).trans
    (mul_le_mul hb ha₂ (norm_nonneg _) (by positivity))
  have h₂ := ((fderiv ℝ u 0).le_opNorm ((D (0,v)-D 0) P Q)).trans
    (mul_le_mul hg ha₃ (norm_nonneg _) hG)
  have h₃ := ((Jet.d2 u v).le_opNorm₂ (fderiv ℝ F (0,v) P) W).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (hh v hv) ha₁ (norm_nonneg _) ha) (norm_nonneg _))
  simp only [D,P,Q,_root_.sub_apply,map_sub,Real.norm_eq_abs,abs_le] at h₁ h₂ h₃
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1],by linarith only [h₁.2,h₂.2,h₃.2]⟩

end MAKH.OrbitCenter
