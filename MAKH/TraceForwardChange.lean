module

public import MAKH.TraceForward

@[expose] public section

noncomputable section
open Set Topology Filter Metric ContinuousLinearMap
open scoped ContDiff
namespace MAKH.TraceForward

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2000000

set_option backward.isDefEq.respectTransparency false in
/-- A common bound and equicontinuity for second derivatives under a fixed C² change of parameters.
Neither the map nor its differential is required to be invertible. -/
theorem bounded_equicontinuous_precomp {K Q : Set V} (hK : IsCompact K) (hQ : Convex ℝ Q)
    {F : V → V} (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x) (hsub : MapsTo F K Q)
    {u w : Z → V → ℝ} (he : ∀ i, ∀ x ∈ K, w i =ᶠ[𝓝 x] u i ∘ F)
    {L B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ i, ∀ z ∈ Q, ContDiffAt ℝ 2 (u i) z ∧
      ‖fderiv ℝ (u i) z‖ ≤ L ∧ ‖Jet.d2 (u i) z‖ ≤ B)
    (hq : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ δ → ‖Jet.d2 (u i) x - Jet.d2 (u i) y‖ < ε) :
    (∃ D : ℝ, ∀ i, ∀ x ∈ K, ‖Jet.d2 (w i) x‖ ≤ D) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ → dist (Jet.d2 (w i) x) (Jet.d2 (w i) y) < ε := by
  let A := fderiv ℝ F
  let H := fderiv ℝ A
  let T (a : V × (V →L[ℝ] ℝ) × (V →L[ℝ] V →L[ℝ] ℝ)) :=
    (compL ℝ V V ℝ a.2.1).comp (H a.1) +
      ((compL ℝ V V ℝ).flip (A a.1)).comp (a.2.2.comp (A a.1))
  let S := K ×ˢ (closedBall (0 : V →L[ℝ] ℝ) L ×ˢ closedBall (0 : V →L[ℝ] V →L[ℝ] ℝ) B)
  let : ProperSpace (V →L[ℝ] V →L[ℝ] ℝ) := FiniteDimensional.proper ℝ (V →L[ℝ] V →L[ℝ] ℝ)
  have hS : IsCompact S :=
    hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hT : ContinuousOn T S := by
    intro a ha
    apply ContinuousAt.continuousWithinAt
    have hc := (hF _ ha.1).fderiv_right (m:=1) le_rfl
    have hd : ContinuousAt A a.1 := hc.continuousAt
    have hh : ContinuousAt H a.1 := (hc.fderiv_right (m:=0) (by simp)).continuousAt
    unfold T
    exact (((compL ℝ V V ℝ).continuous.continuousAt.comp
      (continuousAt_fst.comp continuousAt_snd)).clm_comp (hh.comp continuousAt_fst)).add
        (((compL ℝ V V ℝ).flip.continuous.continuousAt.comp (hd.comp continuousAt_fst)).clm_comp
        ((continuousAt_snd.comp continuousAt_snd).clm_comp (hd.comp continuousAt_fst)))
  let j := fun (i : Z) (x : V) ↦ (x,fderiv ℝ (u i) (F x),Jet.d2 (u i) (F x))
  have hj (i : Z) (x) (hx : x ∈ K) : j i x ∈ S :=
    ⟨hx,mem_closedBall_zero_iff.mpr (hu i _ (hsub hx)).2.1,
      mem_closedBall.mpr ((dist_zero_right (Jet.d2 (u i) (F x))).trans_le (hu i _ (hsub hx)).2.2)⟩
  have hjet (i : Z) (x) (hx : x ∈ K) : Jet.d2 (w i) x = T (j i x) := by
    have hf := (hu i _ (hsub hx)).1
    have dF := (hF x hx).differentiableAt (by simp)
    have ddF := ((hF x hx).fderiv_right (m:=1) le_rfl).differentiableAt_one
    have ddf := (hf.fderiv_right (m:=1) le_rfl).differentiableAt_one
    have eg : fderiv ℝ (w i) =ᶠ[𝓝 x]
        (fun t ↦ ((fderiv ℝ (u i) ∘ F) t).comp (fderiv ℝ F t)) := by
      filter_upwards [(he i x hx).fderiv (𝕜:=ℝ),(hF x hx).eventually (by simp),
        dF.continuousAt.tendsto.eventually (hf.eventually (by simp))] with t ht hF' hf'
      rw [ht,fderiv_comp t (hf'.differentiableAt (by simp)) (hF'.differentiableAt (by simp))]
      rfl
    unfold Jet.d2
    rw [eg.fderiv_eq,fderiv_clm_comp (ddf.comp x dF) ddF,fderiv_comp x ddf dF]
    rfl
  constructor
  · obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn (f:=T) hT
    refine ⟨D,?_⟩
    intro i x hx
    rw [hjet i x hx]
    exact hD _ (hj i x hx)
  intro ε hε
  obtain ⟨η,hη,htrans⟩ := (Metric.uniformContinuousOn_iff (f:=T) (s:=S)).mp
    (hS.uniformContinuousOn_of_continuous (f:=T) hT) ε hε
  obtain ⟨r,hr,hvar⟩ := hq η hη
  have hfc : ContinuousOn F K := fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hsmall⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hfc) (min r (η/(B+1))) (by positivity)
  refine ⟨min η s / 2,by positivity,?_⟩
  intro i x hx y hy hxy
  have hδ := lt_min_iff.mp (hxy.trans_lt (half_lt_self (lt_min hη hs)))
  have hdist := lt_min_iff.mp (hsmall x hx y hy hδ.2)
  rw [hjet i x hx,hjet i y hy]
  apply htrans (x:=j i x) (hj i x hx) (y:=j i y) (hj i y hy)
  simp only [j,Prod.dist_eq]
  refine max_lt hδ.1 (max_lt ?_ ((dist_eq_norm (Jet.d2 (u i) (F x)) (Jet.d2 (u i) (F y))).trans_lt
    (hvar i _ (hsub hx) _ (hsub hy) hdist.1.le)))
  refine (dist_eq_norm _ _).trans_lt ?_
  have hbound := hQ.norm_image_sub_le_of_norm_fderiv_le
    (f:=fderiv ℝ (u i)) (fun z hz ↦ ((hu i z hz).1.fderiv_right (m:=1) le_rfl).differentiableAt_one)
    (fun z hz ↦ (hu i z hz).2.2) (hsub hy) (hsub hx)
  refine hbound.trans_lt ?_
  have hlt := (lt_div_iff₀' (show 0 < B+1 by positivity)).mp hdist.2
  rw [dist_eq_norm] at hlt
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt hlt

set_option backward.isDefEq.respectTransparency false in
/-- Second derivative equicontinuity under a fixed C² change of parameters.
Neither the map nor its differential is required to be invertible. -/
theorem equicontinuous_precomp {K Q : Set V} (hK : IsCompact K) (hQ : Convex ℝ Q)
    {F : V → V} (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F x) (hsub : MapsTo F K Q)
    {u w : Z → V → ℝ} (he : ∀ i, ∀ x ∈ K, w i =ᶠ[𝓝 x] u i ∘ F)
    {L B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ i, ∀ z ∈ Q, ContDiffAt ℝ 2 (u i) z ∧
      ‖fderiv ℝ (u i) z‖ ≤ L ∧ ‖Jet.d2 (u i) z‖ ≤ B)
    (hq : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ δ → ‖Jet.d2 (u i) x - Jet.d2 (u i) y‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ i, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ → dist (Jet.d2 (w i) x) (Jet.d2 (w i) y) < ε :=
  (bounded_equicontinuous_precomp hK hQ hF hsub he hB hu hq).2

end MAKH.TraceForward
