module

public import MAKH.PairedIntegral

@[expose] public section

/-!
# Actual second variation at the maximizing displacement

MA §3.2. Work in local base coordinates and a parallel identification of
the fibers. The endpoint value U(x,v) is an arbitrary locally C² function.
Its dependence jointly on the center x and displacement v is retained.
-/

noncomputable section

open Filter Topology Set MeasureTheory

namespace MAKH.Paired

open Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a line through the origin. -/
def along (u : E → ℝ) (X : E) (s : ℝ) := u (s • X)

theorem along_derivatives {u : E → ℝ} (hu : ContDiffAt ℝ 2 u 0) (X : E) :
    ContDiffAt ℝ 2 (along u X) 0 ∧
    deriv (along u X) 0 = fderiv ℝ u 0 X ∧
    deriv (deriv (along u X)) 0 = fderiv ℝ (fderiv ℝ u) 0 X X := by
  have he : ContDiffAt ℝ 2 u ((0 : ℝ) • X) := by rwa [zero_smul]
  have d : HasDerivAt (fun s : ℝ => s • X) X 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const X
  have h := (he.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 d
  refine ⟨he.comp 0 (contDiffAt_id.smul contDiffAt_const), ?_, ?_⟩
  · rw [zero_smul] at h
    exact h.deriv
  · simpa only [zero_add,along] using! MAKH.Chart.deriv_deriv_line hu X

private theorem test_min {f : ℝ → ℝ} (hm : IsLocalMin f 0) (hc : ContinuousAt f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! hn
  have hx := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [hx,hm] with t ht hu using le_antisymm ht hu
  have hz := he.deriv.deriv_eq
  simp at hz
  exact hn.ne hz

private theorem difference_hessian {f g k : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0)
    (hk : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ k t) {R : ℝ}
    (hk' : HasDerivAt (deriv k) R 0) :
    HasDerivAt (deriv (fun t => f t + g t - k t))
      (deriv (deriv f) 0 + deriv (deriv g) 0 - R) 0 := by
  have h := ((Moving.derivative_differentiable hf).hasDerivAt.add
    (Moving.derivative_differentiable hg).hasDerivAt).sub hk'
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by simp),hg.eventually (by simp),hk] with t a b c
  exact (((a.differentiableAt (by decide)).hasDerivAt.add
    (b.differentiableAt (by decide)).hasDerivAt).sub c.hasDerivAt).deriv

section Fields

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {H h : ℝ → V} {ρ : ℝ}

/-- A test direction may have arbitrarily large norm, since the variation
parameter only has to stay in a direction-dependent interval. -/
theorem feasible_rectangle (hρ : 0 < ρ) (hh : ∀ z ∈ segment, ‖h z‖ ≤ ρ / 2)
    (hH : ContinuousOn H segment) (X : V) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Icc (-a) a, ‖t • X‖ < ρ ∧
      ∀ z ∈ segment, ‖shift h H t z‖ < ρ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have h₁ : ContinuousAt (fun s : ℝ => ‖s • X‖) 0 := by fun_prop
  have h₂ : ContinuousAt (fun s : ℝ => ‖s‖ * M) 0 := by fun_prop
  have ha : ∀ᶠ s : ℝ in 𝓝 0, ‖s • X‖ < ρ ∧ ‖s‖ * M < ρ/2 :=
    (h₁.eventually (gt_mem_nhds (by simpa using hρ))).and
      (h₂.eventually (gt_mem_nhds (by simpa using half_pos hρ)))
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨d/2, half_pos hd, ?_⟩
  intro s hs
  have hball : s ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr hs).trans_lt (half_lt_self hd)
  obtain ⟨hx,hy⟩ := hd' hball
  refine ⟨hx,fun z hz => ?_⟩
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul]
  have hb := (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg s)).trans_lt hy
  linarith [hh z hz]

end Fields

section Deficit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {h H : ℝ → V} {ρ B m p q r L : ℝ} {u w : V → ℝ}
  {U : V × V → ℝ} {ψ : ℝ → ℝ}

/-- A maximizing displacement. Coordinates are centered at the maximizing
base point. Only the value and inequality defining the maximum are used. -/
def Maximizes (m ρ B : ℝ) (u w : V → ℝ) (U : V × V → ℝ)
    (ψ : ℝ → ℝ) (h : ℝ → V) : Prop :=
  (∫ z, U (0,h z) ∂intervalLaw) - u 0 =
    m * Real.exp (w 0) * ψ (√(cost intervalLaw id B h)) ∧
  ∀ x : V, ‖x‖ < ρ → ∀ g : ℝ → V, ContinuousOn g segment →
    (∫ z, g z ∂intervalLaw) = 0 → (∀ z ∈ segment, ‖g z‖ < ρ) →
    0 < cost intervalLaw id B g →
    (∫ z, U (x,g z) ∂intervalLaw) - u x ≤
      m * Real.exp (w x) * ψ (√(cost intervalLaw id B g))

/-- One-parameter restriction of the actual deficit (3.7). -/
def deficit (m B : ℝ) (u w : V → ℝ) (U : V × V → ℝ)
    (ψ : ℝ → ℝ) (h : ℝ → V) (X : V) (H : ℝ → V) (t : ℝ) : ℝ :=
  weighted m B ψ (along w X) h H t + along u X t -
    average U (fun z => (0,h z)) (fun z => (X,H z)) t

/-- The radius constraint and the positivity of the cost are preserved
in both signs. Thus the actual deficit has a local minimum. -/
theorem deficit_min (hρ : 0 < ρ) (hh : ContinuousOn h segment)
    (hb : ∀ z ∈ segment, ‖h z‖ ≤ ρ / 2) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hs : 0 < cost intervalLaw id B h) (hmax : Maximizes m ρ B u w U ψ h)
    (X : V) (hH : ContinuousOn H segment) (hHm : (∫ z, H z ∂intervalLaw) = 0) :
    IsLocalMin (deficit m B u w U ψ h X H) 0 := by
  obtain ⟨a,ha,ha'⟩ := feasible_rectangle hρ hb hH X
  have hc : ContinuousAt (fun t => cost intervalLaw id B (shift h H t)) 0 := by
    simp_rw [cost_shift hh hH]
    fun_prop
  have hz : shift h H 0 = h := by ext; simp [shift]
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < cost intervalLaw id B (shift h H t) :=
    hc.eventually (lt_mem_nhds (by simpa [hz] using hs))
  have he (t : ℝ) : deficit m B u w U ψ h X H t =
      m * Real.exp (w (t • X)) * ψ (√(cost intervalLaw id B (shift h H t))) +
        u (t • X) - ∫ z, U (t • X,shift h H t z) ∂intervalLaw := by
    simp only [deficit, weighted, radius, along, average, affinePath,
      Prod.smul_mk, Prod.mk_add_mk, zero_add, shift]
  have hn : Icc (-a) a ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr ha) ha
  filter_upwards [hn,hp] with t ht ht'
  obtain ⟨hx,hy⟩ := ha' t ht
  have hmean : (∫ z, shift h H t z ∂intervalLaw) = 0 := by
    have hi : Integrable (fun z => t • H z) intervalLaw := (law_int hH).smul t
    rw [show (fun z => shift h H t z) = (fun z => h z + t • H z) from rfl,
      integral_add (law_int hh) hi, integral_smul, hm, hHm, smul_zero, add_zero]
  have hh' := hmax.2 _ hx _ (cont_shift hh hH t) hmean hy ht'
  change deficit m B u w U ψ h X H 0 ≤ deficit m B u w U ψ h X H t
  rw [he, he, hz, zero_smul]
  linarith only [hh',hmax.1]


/-- Endpoint Hessian evaluated at the displaced profile. -/
def endpointB (U : V × V → ℝ) (h : ℝ → V) (X : V) (H : ℝ → V) (z : ℝ) :=
  fderiv ℝ (fderiv ℝ U) (0,h z) (X,H z) (X,H z)

/-- The full quadratic form, including the endpoint Hessian integral. -/
def Q (B r p q L : ℝ) (u w : V → ℝ) (U : V × V → ℝ) (h : ℝ → V) (X : V) (H : ℝ → V) :=
  L*r^2 * (fderiv ℝ (fderiv ℝ w) 0 X X + weightForm B r p q (fderiv ℝ w 0 X) h H) +
    fderiv ℝ (fderiv ℝ u) 0 X X - ∫ z, endpointB U h X H z ∂intervalLaw

/-- Interior profile, local regularity, and the definitions of the
four numbers r, p, q = rp', L. No variation inequality is assumed. -/
def Data (m ρ B r p q L : ℝ) (u w : V → ℝ) (U : V × V → ℝ)
    (ψ : ℝ → ℝ) (h : ℝ → V) : Prop :=
  0 < ρ ∧ ContinuousOn h segment ∧ (∀ z ∈ segment, ‖h z‖ ≤ ρ / 2) ∧
  (∫ z, h z ∂intervalLaw) = 0 ∧ 0 < r ∧ cost intervalLaw id B h = r^2 ∧
  ContDiffAt ℝ 2 w 0 ∧ ContDiffAt ℝ 2 u 0 ∧
  (∀ x : V, ‖x‖ < ρ → ∀ v : V, ‖v‖ < ρ → ContDiffAt ℝ 2 U (x,v)) ∧
  ContDiffAt ℝ 2 ψ r ∧ 0 < ψ r ∧ p = r * deriv ψ r / ψ r ∧
  q + p ^ 2 - p = r ^ 2 * deriv (deriv ψ) r / ψ r ∧
  m * Real.exp (w 0) * ψ r = L*r^2

theorem deficit_hessian (hd : Data m ρ B r p q L u w U ψ h)
    (X : V) (hH : ContinuousOn H segment) :
    ContinuousAt (deficit m B u w U ψ h X H) 0 ∧
    HasDerivAt (deriv (deficit m B u w U ψ h X H)) (Q B r p q L u w U h X H) 0 := by
  obtain ⟨hρ,hh,hb,_,hr,hs,hw,hu,hU,hψ,hpos,hp,hq,hD⟩ := hd
  obtain ⟨a,ha,ha'⟩ := feasible_rectangle hρ hb hH X
  let y := fun z => ((0 : V),h z)
  let Y := fun z => (X,H z)
  have hy : ContinuousOn y segment := continuousOn_const.prodMk hh
  have hY : ContinuousOn Y segment := continuousOn_const.prodMk hH
  have hc : ∀ b ∈ Icc (-a) a ×ˢ segment, ContDiffAt ℝ 2 U (affinePath y Y b) := by
    intro b hb
    obtain ⟨hx,hv⟩ := ha' b.1 hb.1
    have he : affinePath y Y b = (b.1 • X,shift h H b.1 b.2) := by
      simp [y,Y,affinePath,shift]
    rw [he]
    exact hU _ hx _ (hv _ hb.2)
  obtain ⟨hi,_,hi₂⟩ := average_hessian hy hY ha hc
  obtain ⟨hw',hw₁,hw₂⟩ := along_derivatives hw X
  obtain ⟨hu',_,hu₂⟩ := along_derivatives hu X
  obtain ⟨hc',hval⟩ := weighted_second hh hH hr hs hw' hψ hpos hp hq m
  have hf := difference_hessian hc' hu' hi hi₂
  rw [hval,hw₁,hw₂,hu₂,show along w X 0 = w 0 by simp [along],hD] at hf
  exact ⟨(hc'.continuousAt.add hu'.continuousAt).sub hi.self_of_nhds.continuousAt,hf⟩

/-- Positivity for every continuous centered test follows from the
two-sided maximum inequality, even for tests of unboundedly large size. -/
theorem Q_nonneg (hd : Data m ρ B r p q L u w U ψ h)
    (hmax : Maximizes m ρ B u w U ψ h) (X : V)
    (hH : ContinuousOn H segment) (hHm : (∫ z, H z ∂intervalLaw) = 0) :
    0 ≤ Q B r p q L u w U h X H := by
  obtain ⟨hc,hd'⟩ := deficit_hessian hd X hH
  obtain ⟨hρ,hh,hb,hm,hr,hs,_⟩ := hd
  have hp : 0 < cost intervalLaw id B h := by rw [hs]; positivity
  rw [← hd'.deriv]
  exact test_min (deficit_min hρ hh hb hm hp hmax X hH hHm) hc

end Deficit

end MAKH.Paired
