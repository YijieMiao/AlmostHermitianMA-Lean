module

public import MAKH.ViscInteriorCompare

@[expose] public section

noncomputable section
namespace MAKH.ViscIsometry

open MAKH.Frozen MAKH.Perron Matrix Set Metric Filter Topology

variable {V W d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [InnerProductSpace ℝ V] [InnerProductSpace ℝ W] in
private theorem mem_ball_map [NormedSpace ℝ V] [NormedSpace ℝ W]
    (T : W ≃ₗᵢ[ℝ] V) {x : W} {r : ℝ} (hx : x ∈ ball (0:W) r) :
    T x ∈ ball (0:V) r := by
  simpa only [mem_ball_zero_iff,T.norm_map] using hx

/-- The actual second Fréchet derivative is transported in both arguments. -/
theorem d2_comp (T : W ≃ₗᵢ[ℝ] V) {f : V → ℝ} {x : W}
    (hf : ContDiffAt ℝ 2 f (T x)) (v w : W) :
    Jet.d2 (f ∘ T) x v w = Jet.d2 f (T x) (T v) (T w) := by
  let M := T.toContinuousLinearEquiv.toContinuousLinearMap
  have he : fderiv ℝ (f ∘ T) =ᶠ[𝓝 x] fun z => (fderiv ℝ f (T z)).comp M := by
    filter_upwards [T.continuousAt.eventually (hf.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z T.hasFDerivAt).fderiv
  let J := (ContinuousLinearMap.compL ℝ W V ℝ).flip M
  have hd := J.hasFDerivAt.comp x
    (((hf.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp x T.hasFDerivAt)
  rw [Jet.d2,he.fderiv_eq]
  change fderiv ℝ (J ∘ (fderiv ℝ f ∘ T)) x v w = _
  rw [hd.fderiv]
  rfl

theorem hessian_comp (T : W ≃ₗᵢ[ℝ] V) {a : d → W} {b : d → V}
    (ha : ∀ i, T (a i) = b i) {f : V → ℝ} {x : W}
    (hf : ContDiffAt ℝ 2 f (T x)) :
    hessian a (f ∘ T) x = hessian b f (T x) := by
  ext i j
  change Jet.d2 (f ∘ T) x (a i) (a j) = Jet.d2 f (T x) (b i) (b j)
  rw [d2_comp T hf,ha,ha]

theorem norm_fderiv_comp (T : W ≃ₗᵢ[ℝ] V) {f : V → ℝ} {x : W}
    (hf : ContDiffAt ℝ 2 f (T x)) :
    ‖fderiv ℝ (f ∘ T) x‖ = ‖fderiv ℝ f (T x)‖ := by
  have he (v : W) : fderiv ℝ (f ∘ T) x v = fderiv ℝ f (T x) (T v) := by
    rw [((hf.differentiableAt (by simp)).hasFDerivAt.comp x T.hasFDerivAt).fderiv]
    rfl
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [he]
    simpa only [T.norm_map] using (fderiv ℝ f (T x)).le_opNorm (T v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    simpa only [he,T.apply_symm_apply,T.symm.norm_map] using
      (fderiv ℝ (f ∘ T) x).le_opNorm (T.symm v)

private theorem norm_bilinear (T : W ≃ₗᵢ[ℝ] V)
    {P : W →L[ℝ] W →L[ℝ] ℝ} {Q : V →L[ℝ] V →L[ℝ] ℝ}
    (he : ∀ v w, P v w = Q (T v) (T w)) : ‖P‖ = ‖Q‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg Q) fun v w => ?_
    rw [he]
    simpa only [T.norm_map] using Q.le_opNorm₂ (T v) (T w)
  · refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg P) fun v w => ?_
    simpa only [he,T.apply_symm_apply,T.symm.norm_map] using P.le_opNorm₂ (T.symm v) (T.symm w)

theorem norm_d2_comp (T : W ≃ₗᵢ[ℝ] V) {f : V → ℝ} {x : W}
    (hf : ContDiffAt ℝ 2 f (T x)) : ‖Jet.d2 (f ∘ T) x‖ = ‖Jet.d2 f (T x)‖ :=
  norm_bilinear T (d2_comp T hf)

theorem norm_d2_sub_comp (T : W ≃ₗᵢ[ℝ] V) {f : V → ℝ} {x y : W}
    (hf : ContDiffAt ℝ 2 f (T x)) (hg : ContDiffAt ℝ 2 f (T y)) :
    ‖Jet.d2 (f ∘ T) x - Jet.d2 (f ∘ T) y‖ = ‖Jet.d2 f (T x) - Jet.d2 f (T y)‖ :=
  norm_bilinear T (by intro v w;simp only [_root_.sub_apply,d2_comp T hf,d2_comp T hg])

/-- Transfer of both classes of viscosity tests. No differentiability
of u is used in changing variables. -/
theorem transport (T : W ≃ₗᵢ[ℝ] V) {a : d → W} {b : d → V}
    (ha : ∀ i, T (a i) = b i) {u : V → ℝ} {G : Matrix d d ℝ → ℝ}
    (hs : IsSubsolution b G u) (ht : IsSupersolution b G u) :
    IsSubsolution a G (u ∘ T) ∧ IsSupersolution a G (u ∘ T) := by
  have he (i : d) : T.symm (b i) = a i := by rw [← ha,T.symm_apply_apply]
  have hd (x : W) (q : W → ℝ) (hq : ContDiffAt ℝ 2 q x) :
      ContDiffAt ℝ 2 (q ∘ T.symm) (T x) ∧
        hessian b (q ∘ T.symm) (T x) = hessian a q x := by
    have hqx : ContDiffAt ℝ 2 q (T.symm (T x)) := by rwa [T.symm_apply_apply]
    exact ⟨hqx.comp _ T.symm.contDiff.contDiffAt,
      (hessian_comp T.symm he hqx).trans (by rw [T.symm_apply_apply])⟩
  have hlim (x : W) : Tendsto T.symm (𝓝 (T x)) (𝓝 x) := by
    simpa only [T.symm_apply_apply] using (T.symm.continuousAt (x := T x)).tendsto
  constructor
  · intro x hx q hq hm
    rw [← (hd x q hq).2]
    apply hs (T x) (mem_ball_map T hx) _ (hd x q hq).1
    filter_upwards [(hlim x).eventually hm] with z hz
    simpa only [Pi.sub_apply,Function.comp_apply,T.apply_symm_apply,T.symm_apply_apply] using hz
  · intro x hx q hq hm
    rw [← (hd x q hq).2]
    apply ht (T x) (mem_ball_map T hx) _ (hd x q hq).1
    filter_upwards [(hlim x).eventually hm] with z hz
    simpa only [Pi.sub_apply,Function.comp_apply,T.apply_symm_apply,T.symm_apply_apply] using hz

end MAKH.ViscIsometry
