module

public import DiniEndpoint.ABVariation

/-!
# From the global maximum to a local test in a moving frame

A smooth directional support is constructed using the second derivative
of the exponential pullback. The maximum test also accepts any sharper
support touching at the same point.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.AB

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {u v w q : M → ℝ} {x : M}

open MAKH.OrbitCenter MAKH.Profile
variable {p : ℕ} {K t μ β ρ L U d m δ : ℝ} {c : M → ℝ}
    {F : Frame (I:=I) x} {X z : TangentSpace I x}

/-- The pulled-back differential in the linear term. -/
def covector (v : M → ℝ) (F : Frame (I:=I) x) (a : TangentSpace I x) :=
  (mvfderiv I v (riemannianExp I M x a)).comp
    (F a : TangentSpace I x →L[ℝ] TangentSpace I (riemannianExp I M x a))

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompactSpace M] in
theorem covector_smooth (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hδ : 0 < δ) (hf : SmoothFrame δ F) :
    ContDiffAt ℝ ∞ (covector v F) 0 := by
  let T (a y : TangentSpace I x) := mvfderiv I v (riemannianExp I M x a) (F a y)
  have hT : ContDiffAt ℝ ∞ (Function.uncurry T) (0,0) := by
    have h := (hv.contMDiff_mvfderiv_apply (m:=∞) (by simp)).contMDiffAt
      (x:=lift F (0,0))
    exact (h.comp (0,0) (hf.2 0 (by simpa using hδ) 0)).contDiffAt
  have ht := Profile.smooth_partial_derivative (f:=T) hT
  have hk : ContDiffAt ℝ ∞ (fun a : TangentSpace I x => (a,(0:TangentSpace I x))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  have eq : (Function.uncurry (fun y => fderiv ℝ (T y))) ∘
      (fun a : TangentSpace I x => (a,(0:TangentSpace I x))) = covector v F := by
    funext a
    exact (covector v F a).hasFDerivAt.fderiv
  rw [← eq]
  exact ht.comp (f:=fun a : TangentSpace I x => (a,(0:TangentSpace I x))) _ hk

/-- The second derivative in a fixed unit direction in each tangent
fiber of an orthonormal frame. -/
def ray (v : M → ℝ) (F : Frame (I:=I) x) (X a : TangentSpace I x) :=
  hessian I v (riemannianExp I M x a) (F a X) (F a X)

theorem ray_smooth (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hδ : 0 < δ) (hf : SmoothFrame δ F)
    (X : TangentSpace I x) : ContDiffAt ℝ ∞ (ray v F X) 0 := by
  let f (a : TangentSpace I x) :=
    tangentPotential I v (fun _ => 1) (riemannianExp I M x a) ∘ F a
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,0) := by
    have hy := endpoint_smooth hf hv 0 (by simpa using hδ) 0
    exact (hy.sub ((base_smooth hv x).contDiffAt.comp (0,0) contDiffAt_fst)).div_const 1
  have hh := smooth_partial_derivative (f:=fun a => fderiv ℝ (f a))
    (smooth_partial_derivative (f:=f) h)
  have ht : ContDiffAt ℝ ∞ (fun a : TangentSpace I x => Jet.d2 (f a) 0) 0 :=
    hh.comp (f:=fun a : TangentSpace I x => (a,(0:TangentSpace I x))) (0:TangentSpace I x) (contDiffAt_id.prodMk contDiffAt_const)
  have he : ray v F X = fun a => Jet.d2 (f a) 0 X X := by
    funext a
    have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => (1:ℝ)) := contMDiff_const
    have hs := tangent_smooth hv h1 (fun _ => one_pos)
    dsimp [f,ray]
    rw [frame_hess _ (hs _),map_zero,(normal_jet hv h1 (fun _ => one_pos) _ _).2,div_one]
  rw [he]
  exact (ht.clm_apply contDiffAt_const).clm_apply contDiffAt_const

def supports (p : ℕ) (K : ℝ) (v q : M → ℝ) (X : TangentSpace I x)
    (s : TangentSpace I x → ℝ) : Prop :=
  ContDiffAt ℝ 2 s 0 ∧ s 0 = score p K v q x X ∧
  ∀ᶠ a in 𝓝 (0:TangentSpace I x), ∃ Y : TangentSpace I (riemannianExp I M x a),
    ‖Y‖ = 1 ∧ s a ≤ score p K v q (riemannianExp I M x a) Y

theorem Peak.support (h : Peak p u v w q c K t μ β ρ L U d m x X z)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hq : ContMDiff I 𝓘(ℝ) ∞ q)
    (hp : 0 < p) (hδ : 0 < δ) (hf : SmoothFrame δ F) :
    ∃ s, supports p K v q X s := by
  have he : ray v F X 0 = hessian I v x X X :=
    congrArg (fun r : TangentBundle I M => hessian I v r.1 r.2 r.2) (hf.1 X)
  have hpos : 0 < ray v F X 0 / K := by
    rw [he]
    by_contra! hn
    have hb := h.high
    rw [score,weight,max_eq_right hn,zero_pow hp.ne',mul_zero] at hb
    norm_num at hb
  let s := fun a => weight p (ray v F X a / K) (base (I:=I) q x a)
  have hr := (ray_smooth hv hδ hf X).div_const K
  refine ⟨s,?_,?_,Eventually.of_forall fun a => ⟨F a X,by simpa using h.unit,le_rfl⟩⟩
  · have hc := ((contDiffAt_const (x:=(0:TangentSpace I x)) (c:=(p:ℝ))).mul (base_smooth hq x).contDiffAt).exp
    refine ((hc.mul (hr.pow p)).of_le (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hpos)] with a ha
    exact congrArg (fun m => Real.exp (p * base (I:=I) q x a) * m^p) (max_eq_left (le_of_lt ha))
  · simp only [s,he,base_zero,score]

def supportedPlane (v w c : M → ℝ) (K b : ℝ) (F : Frame (I:=I) x)
    (s : TangentSpace I x → ℝ) :=
  plane K b (fun a => s a - b * base (I:=I) v x a) (base (I:=I) c x)
    (covector v F) (endpoint w F)

omit [IsRiemannianManifold I M] [CompactSpace M] in
theorem Peak.local_max (h : Peak p u v w q c K t μ β ρ L U d m x X z)
    (hf : Centered F) {s : TangentSpace I x → ℝ} (hs : supports p K v q X s) :
    IsLocalMax (supportedPlane v w (penaltyAt L β c) K (L/t) F s) (0,z) := by
  let G := supportedPlane v w (penaltyAt L β c) K (L/t) F s
  have eq : G (0,z) = test p K (L/t) v w q (penaltyAt L β c) x X z := by
    have hd : covector v F 0 z = mvfderiv I v x z :=
      congrArg (fun r : TangentBundle I M => mvfderiv I v r.1 r.2) (hf z)
    simp only [G,supportedPlane,plane,hs.2.1,hd,base_zero,endpoint_zero hf,test]
    unfold base
    ring
  change ∀ᶠ a in 𝓝 ((0:TangentSpace I x),z), G a ≤ G (0,z)
  rw [eq]
  filter_upwards [(continuous_fst.tendsto ((0:TangentSpace I x),z)).eventually hs.2.2,
    (continuous_snd.norm.tendsto ((0:TangentSpace I x),z)).eventually
      (gt_mem_nhds h.interior)] with a ha hz
  obtain ⟨Y,hY,hy⟩ := ha
  refine le_trans ?_ (h.maximum _ Y (F a.1 a.2) hY (by simpa using le_of_lt hz))
  simp only [G,supportedPlane,plane,base,endpoint,covector,ContinuousLinearMap.comp_apply,
    test,LinearIsometryEquiv.norm_map]
  change s a.1 - _ + _ ≤ _
  linarith! only [hy]


/-- Exact formula for the mixed and vertical entries of the normalized
negative Hessian in the coordinates of the comparison. -/
theorem Peak.second (h : Peak p u v w q c K t μ β ρ L U d m x X z)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hc : ContMDiff I 𝓘(ℝ) ∞ c) (hK : 0 < K) (ht : 0 < t) (hL : 0 < L)
    (hδ : 0 < δ) (hf : SmoothFrame δ F)
    {s : TangentSpace I x → ℝ} (hs : supports p K v q X s) :
    let b := L/t
    let f := supportedPlane v w (penaltyAt L β c) K b F s
    let Q := negForm K b f (0,z)
    let a := base (I:=I) (penaltyAt L β c) x
    fderiv ℝ f (0,z) = 0 ∧ (∀ W Y, Q W Y = Q Y W) ∧ (∀ W, 0 ≤ Q W W) ∧
    ∀ D Y, Q D (0,Y) =
      (fderiv ℝ (covector v F) 0 D.1 Y - Jet.d2 (endpoint w F) (0,z) D (0,Y))/K +
      inner ℝ D.2 Y * penaltyAt L β c x + inner ℝ z Y * fderiv ℝ a 0 D.1 := by
  intro b f Q a
  have hb : 0 < b := div_pos hL ht
  have hz : ‖(0:TangentSpace I x)‖ < δ := by simpa using hδ
  have hs' : ContDiffAt ℝ 2 (fun y => s y - b * base (I:=I) v x y) 0 :=
    hs.1.sub (contDiffAt_const.mul ((base_smooth hv x).of_le (by simp)).contDiffAt)
  have hc' : ContDiffAt ℝ 2 a 0 :=
    ((base_smooth (φ:=penaltyAt L β c) (hc.add contMDiff_const) x).of_le (by simp)).contDiffAt
  have hl := (covector_smooth hv hδ hf).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  have he := (endpoint_smooth hf hw 0 hz z).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  have hr : ContDiffAt ℝ 2 f (0,z) := plane_regular (a:=(0,z)) hs' hc' hl he K b
  obtain ⟨hd,hsy,hps⟩ := at_peak hr (h.local_max hf.1 hs) hK hb
  refine ⟨hd,hsy,hps,?_⟩
  intro D Y
  dsimp only [Q,f,supportedPlane]
  rw [negForm_eval,plane_mixed (a:=(0,z)) hs' hc' hl he K b D Y,
    show a 0 = penaltyAt L β c x from base_zero _ _]
  field_simp
  ring

end MAKH.AB
