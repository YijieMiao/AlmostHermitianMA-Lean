module

public import MAKH.ViscInteriorIntegral
public import MAKH.ViscInteriorPullback
public import MAKH.FrozenChainDifference

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open Set Metric Filter Topology InnerProductSpace MeasureTheory Matrix MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d]
    {G : Matrix d d ℝ → ℝ} {u f q : V → ℝ}

omit [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] in
private theorem symm_hessian (e : d → V) {x : V} (hc : ContDiffAt ℝ 2 q x) :
    (hessian e q x).IsHermitian := by
  ext i j
  rw [conjTranspose_apply,star_trivial]
  exact hc.isSymmSndFDerivAt (by simp) (e j) (e i)

private theorem forbidden_contact (e : OrthonormalBasis d ℝ V)
    (hu : Perron.IsSubsolution e G u) (hq : ContDiff ℝ 2 q)
    {A : Matrix d d ℝ} {b : ℝ}
    (hsep : ∀ H : Matrix d d ℝ, H.IsHermitian → 0 ≤ G H → b < (A * H).trace)
    {T : V ≃L[ℝ] V} (hT : ∀ (P : V → ℝ) (y : V), ContDiffAt ℝ 2 P (T y) →
      Laplacian.laplacian (P ∘ T) y = (A * hessian e P (T y)).trace)
    {x z y : V} (hsmall : (A * hessian e q (x + T y)).trace < b)
    (hz : x + T y - z ∈ ball (0:V) 1)
    (hf : ∀ᶠ p in 𝓝 (x + T y), f (p-z) = u (p-z))
    {h : V → ℝ} (hh : HarmonicAt h y)
    (hm : IsLocalMax ((fun t => f (x+T t-z) - q (x+T t)) - h) y) :
    False := by
  let t := x + T y - z
  let P := h ∘ T.symm
  have hP : ContDiffAt ℝ 2 P (T y) :=
    (show ContDiffAt ℝ 2 h (T.symm (T y)) by simpa using hh.1).comp _ T.symm.contDiff.contDiffAt
  have he : (A * hessian e P (T y)).trace = 0 := by
    rw [← hT _ y hP, show P ∘ T = h by ext; simp [P]]
    exact hh.2.self_of_nhds
  let Q := fun s => q (z + s)
  let R := fun s => P ((z-x)+s)
  have hcQ : ContDiffAt ℝ 2 Q t := hq.contDiffAt.comp _ (by fun_prop)
  have eq₁ : z+t = x+T y := by unfold t;abel
  have eq₂ : z-x+t = T y := by unfold t;abel
  have hcR : ContDiffAt ℝ 2 R t :=
    (show ContDiffAt ℝ 2 P (z-x+t) by rwa [eq₂]).comp _ (by fun_prop)
  have hm' : IsLocalMax (u - (Q+R)) t := by
    have h₁ : Tendsto (fun s => z+s) (𝓝 t) (𝓝 (x+T y)) := by
      rw [← eq₁]; exact (continuous_const.add continuous_id).continuousAt
    have h₂ : Tendsto (fun s => T.symm (z-x+s)) (𝓝 t) (𝓝 y) := by
      have hc : Continuous (fun s => T.symm (z-x+s)) := by fun_prop
      simpa only [eq₂,T.symm_apply_apply] using (hc.continuousAt (x := t)).tendsto
    filter_upwards [h₁.eventually hf,h₂.eventually hm] with s hs hms
    simp only [Pi.sub_apply, Pi.add_apply, Q, R, P, Function.comp_apply,
      T.apply_symm_apply,eq₁,eq₂,T.symm_apply_apply,
      show x + (z-x+s) = z+s by abel, show z+s-z = s by abel] at hms ⊢
    have h0 := hf.self_of_nhds
    rw [show z+s-z = s by abel] at hs
    rw [h0,hs] at hms
    unfold t
    linarith only [hms]
  have hb := hsep _ (symm_hessian e (hcQ.add hcR)) (hu t hz _ (hcQ.add hcR) hm')
  change b < (A * hessian e (Q+R) t).trace at hb
  rw [Perron.hessian_add e hcQ hcR,translated_hessian e q,translated_hessian e P,
    eq₁,eq₂,mul_add,trace_add,he,add_zero] at hb
  exact hb.not_ge hsmall.le

variable [Nonempty d] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Local preservation of a viscosity subsolution by a nonnegative convolution.
The function f need only coincide with u on the part of the domain sampled
near x. Neither elliptic regularity nor a smooth representation of u is assumed. -/
theorem convolution_is_classical_subsolution (e : OrthonormalBasis d ℝ V)
    {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hu : Perron.IsSubsolution e G u) {k : V → ℝ} (hc : Continuous k)
    (hs : HasCompactSupport k) (hn : ∀ z, 0 ≤ k z) (hi : ∫ z, k z ∂μ = 1)
    (hf : Continuous f) (hq : ContDiff ℝ 2 q)
    (he : ∀ x, q x = ∫ z, k z * f (x-z) ∂μ)
    {x : V} (hx : ∀ᶠ p in 𝓝 x, ∀ z, k z ≠ 0 →
      p-z ∈ ball (0:V) 1 ∧ f (p-z) = u (p-z)) :
    0 ≤ G (hessian e q x) := by
  by_contra! hneg
  obtain ⟨A,b,hA,hb,hsep⟩ := separate hl hL hG (symm_hessian e hq.contDiffAt) hneg
  obtain ⟨T,hT⟩ := exists_pullback e hA
  have hcont : ContinuousAt (fun p => (A * hessian e q p).trace) x :=
    ((continuous_const (y := A)).mul continuous_id).matrix_trace.continuousAt.comp
      (Perron.continuousAt_hessian e hq.contDiffAt)
  let S := fun t => x+T t
  have hS : Continuous S := by unfold S;fun_prop
  have ht : Tendsto S (𝓝 0) (𝓝 x) := by
    simpa only [S,map_zero,add_zero] using (hS.continuousAt (x := 0)).tendsto
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually ((hcont.eventually (gt_mem_nhds hb)).and hx.eventually_nhds))
  obtain ⟨z,hz,h,hh,y,hy,hm⟩ :=
    exists_harmonic_contact hc hs hn hi hf hq.continuous he hr hS
  obtain ⟨hsmall,hy'⟩ := hr' hy
  exact forbidden_contact e hu hq hsep hT hsmall (hy'.self_of_nhds z hz).1
    (hy'.mono fun _ h' => (h' z hz).2) (hh y hy) hm

end MAKH.ViscInterior
