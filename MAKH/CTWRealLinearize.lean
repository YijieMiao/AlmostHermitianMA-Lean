module

public import MAKH.CTWRealRegOps

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal
namespace MAKH.Boot

variable {V Z W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {U : Set V} {k : ℕ} {f : V → Z}

/-- Differentiate a nonlinear scalar equation, treating its old state and the
prescribed derivative of its first slot as parameters of the new equation. -/
def prolong (F : Z × W → ℝ) (q : ((Z × W) × Z) × W) : ℝ :=
  D F q.1.1 (q.1.2, q.2)

theorem prolong_cd {F : Z × W → ℝ} {q : ((Z × W) × Z) × W}
    (h : ContDiffAt ℝ ∞ F q.1.1) : ContDiffAt ℝ ∞ (prolong F) q := by
  exact ((h.fderiv_right (m := ∞) (by simp)).comp q
    (contDiffAt_fst.fst)).clm_apply (contDiffAt_fst.snd.prodMk contDiffAt_snd)

theorem prolong_D {F : Z × W → ℝ} {q : ((Z × W) × Z) × W}
    (h : ContDiffAt ℝ ∞ F q.1.1) (b : W) :
    D (prolong F) q (0,b) = D F q.1.1 (0,b) := by
  let a : ((Z × W) × Z) × W →L[ℝ] Z × W :=
    (ContinuousLinearMap.fst ℝ (Z × W) Z).comp (ContinuousLinearMap.fst ℝ _ _)
  let c : ((Z × W) × Z) × W →L[ℝ] Z × W :=
    ((ContinuousLinearMap.snd ℝ (Z × W) Z).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have hd : DifferentiableAt ℝ (D F) (a q) :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change (fderiv ℝ (fun y => ((D F ∘ ⇑a) y) (c y)) q) (0,b) = _
  rw [fderiv_clm_apply (hd.comp q a.differentiableAt) c.differentiableAt,
    fderiv_comp q hd a.differentiableAt, a.fderiv, c.fderiv]
  change D F q.1.1 (0,b) + (fderiv ℝ (D F) (a q)) 0 (c q) = _
  rw [map_zero, zero_apply, add_zero]

theorem prolong_elliptic {F : Data V Z → ℝ} {q : Data V (Data V Z × Z)}
    (h : ContDiffAt ℝ ∞ F q.1.1) (he : Elliptic F q.1.1) :
    Elliptic (prolong F) q := by
  intro v hv
  exact (prolong_D (q := q) h (0, (innerSL ℝ v).smulRight (innerSL ℝ v))).symm ▸ he v hv

theorem swap {x : V} (h : ContDiffAt ℝ 2 f x) (v : V) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x = fderiv ℝ (fderiv ℝ f) x v := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  ext w
  simpa using h.isSymmSndFDerivAt (by simp) w v

def params (z : V → Z) (u : V → ℝ) (v x : V) : Data V Z × Z :=
  (state z u x, fderiv ℝ z x v)

theorem parameter_chain {x : V} {F : Z → ℝ} {g : V →L[ℝ] Z}
    (hf : HasFDerivAt f g x) (h : ContDiffAt ℝ ∞ F (f x))
    (hn : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] F ∘ f) (v : V) :
    D F (f x) (g v) = 0 := by
  have hc := (h.differentiableAt (by simp)).hasFDerivAt.comp x hf
  have hlin := (hc.congr_of_eventuallyEq hn).unique (hasFDerivAt_const (0:ℝ) x)
  exact DFunLike.congr_fun hlin v

theorem prolong_eq {F : Data V Z → ℝ} {z : V → Z} {u : V → ℝ}
    (ho : IsOpen U) (hz : DifferentiableOn ℝ z U) (hu : ContDiffOn ℝ 3 u U)
    (hzero : ∀ x ∈ U, F (state z u x) = 0) (v x : V) (hx : x ∈ U)
    (h : ContDiffAt ℝ ∞ F (state z u x)) :
    prolong F (state (params z u v) (fun y => fderiv ℝ u y v) x) = 0 := by
  have hp := (hu.fderiv_of_isOpen ho (m := 2) (by norm_num)).contDiffAt (ho.mem_nhds hx)
  have hr := hp.fderiv_right (m := 1) (by norm_num)
  have he : fderiv ℝ (fun y => fderiv ℝ u y v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fderiv ℝ u) y v) :=
    (ho.eventually_mem hx).mono fun y hy => swap ((hu.contDiffAt (ho.mem_nhds hy)).of_le
      (by norm_num)) v
  have hz' := (hz.differentiableAt (ho.mem_nhds hx)).hasFDerivAt
  have hs := hz'.prodMk (((hp.differentiableAt (by norm_num)).hasFDerivAt).prodMk
    (hr.differentiableAt one_ne_zero).hasFDerivAt)
  have hn : (fun _ => (0:ℝ)) =ᶠ[𝓝 x] F ∘ state z u :=
    (ho.eventually_mem hx).mono fun y hy => (hzero y hy).symm
  change D F (state z u x) (fderiv ℝ z x v, fderiv ℝ (fun y => fderiv ℝ u y v) x,
    fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y v)) x) = 0
  rw [he.eq_of_nhds, he.fderiv_eq, swap hp v]
  exact parameter_chain hs h hn v

end MAKH.Boot
