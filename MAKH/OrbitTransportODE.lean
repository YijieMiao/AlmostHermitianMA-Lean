module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology NNReal
namespace MAKH.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000

/-- Continuous dependence of a linear evolution on a compact parameter set.
The solutions need only be specified on the closed unit interval. -/
theorem family_ode {s : Set ℝ} (hs : IsCompact s)
    {A : ℝ → ℝ → E →L[ℝ] E} {Y : ℝ → ℝ → E}
    (hA : ContinuousOn (fun z : ℝ × ℝ => A z.1 z.2) (s ×ˢ Icc 0 1))
    (hy : ∀ u ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (Y u) (A u t (Y u t)) (Icc 0 1) t)
    (h0 : ∀ u ∈ s, ∀ v ∈ s, Y u 0 = Y v 0) :
    ContinuousOn (fun z : ℝ × ℝ => Y z.1 z.2) (s ×ˢ Icc 0 1) := by
  let I := Icc (0:ℝ) 1
  have hc (u : ℝ) (hu : u ∈ s) : ContinuousOn (Y u) I :=
    fun t ht => (hy u hu t ht).continuousWithinAt
  have hd (u : ℝ) (hu : u ∈ s) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (Y u) (A u t (Y u t)) (Ici t) t :=
    (hy u hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hcomp : IsCompact (s ×ˢ I) := hs.prod isCompact_Icc
  obtain ⟨K,hK⟩ := hcomp.exists_bound_of_continuousOn hA
  rw [Metric.continuousOn_iff]
  rintro ⟨u,t⟩ ⟨hu,ht⟩ ε hε
  let k : ℝ≥0 := ⟨K,(norm_nonneg _).trans (hK (u,t) ⟨hu,ht⟩)⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc u hu)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp
    ((gronwallBound_continuous_ε 0 k 1).continuousAt (x:=0)) (ε/2) (half_pos hε)
  have hδ'' : gronwallBound 0 k (δ/2) 1 < ε/2 := by
    have he := hδ' (x:=δ/2) (by rw [dist_zero_right,Real.norm_of_nonneg (by positivity)]
                                exact half_lt_self hδ)
    rw [gronwallBound_ε0_δ0,dist_zero_right] at he
    exact lt_of_le_of_lt (Real.le_norm_self _) he
  obtain ⟨a,ha,h₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hA) (δ/2/(B+1)) (by positivity)
  obtain ⟨b,hb,h₂⟩ := Metric.continuousOn_iff.mp (hc u hu) t ht (ε/2) (half_pos hε)
  refine ⟨min a b,lt_min ha hb,?_⟩
  rintro ⟨v,r⟩ ⟨hv,hr⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hvu : dist v u < a := (max_lt_iff.mp (lt_min_iff.mp hdist).1).1
  have hrt : dist r t < b := (max_lt_iff.mp (lt_min_iff.mp hdist).2).2
  have hl (q : ℝ) (hq : q ∈ Ico (0:ℝ) 1) :
      LipschitzOnWith k (A v q) univ :=
    (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (K:=k) (f:=A v q) (hK (v,q) ⟨hv,Ico_subset_Icc_self hq⟩)).lipschitzOnWith
  have hf (q : ℝ) (hq : q ∈ Ico (0:ℝ) 1) :
      dist (A u q (Y u q)) (A v q (Y u q)) ≤ δ/2 := by
    have hq' := Ico_subset_Icc_self hq
    have he : dist (A u q) (A v q) < δ/2/(B+1) :=
      h₁ (u,q) ⟨hu,hq'⟩ (v,q) ⟨hv,hq'⟩
        (by rw [Prod.dist_eq]; exact max_lt (by exact (dist_comm u v).trans_lt hvu) (by simpa))
    rw [dist_eq_norm] at he ⊢
    refine ((A u q - A v q).le_opNorm (Y u q)).trans ?_
    exact (mul_le_mul_of_nonneg_left ((hB q hq').trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans ((lt_div_iff₀ (by positivity)).mp he).le
  have h := dist_le_of_approx_trajectories_ODE_of_mem (s:=fun _ => univ)
    (v:=fun q => A v q) (δ:=0) (εf:=0) hl (hc v hv) (hd v hv) (by simp)
      (fun _ _ => mem_univ _) (hc u hu) (hd u hu) hf (fun _ _ => mem_univ _)
      (by simp [h0 v hv u hu]) r hr
  rw [zero_add,sub_zero] at h
  have hh := h.trans (gronwallBound_mono le_rfl (half_pos hδ).le k.coe_nonneg hr.2)
  exact (dist_triangle _ (Y u r) _).trans_lt
    ((add_lt_add (hh.trans_lt hδ'') (h₂ _ hr hrt)).trans_eq (add_halves _))

end MAKH.Orbit

