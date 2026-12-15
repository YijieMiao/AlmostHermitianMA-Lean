module

public import DiniEndpoint.ABLLHessian
public import MAKH.OrbitCenterUniform
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic

/-!
# Choosing a frame parallel at the centre

A normal orthonormal frame is obtained by applying Gram-Schmidt to the
normal coordinate fields. Its sections have vanishing covariant derivative
at the centre, without any assumption of flatness.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology CovariantDerivative
open scoped ContDiff Manifold Classical
namespace MAKH.AB.Largest
open MAKH.OrbitCenter

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {x : M} {δ : ℝ} {U : Set (TangentSpace I x)}
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

structure Normal (x : M) where
  frame : Frame (I:=I) x
  radius : ℝ
  pos : 0 < radius
  smooth : SmoothFrame radius frame
  field : TangentSpace I x → ∀ y : M, TangentSpace I y
  center : ∀ V, field V x = V
  regular : ∀ V, ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞
    (fun y : M => (⟨y,field V y⟩ : TangentBundle I M)) z
  norm : ∀ V, ∀ᶠ y in 𝓝 x, ‖field V y‖ = ‖V‖
  parallelAt : ∀ V, leviCivitaConnection I M (field V) x = 0
  agrees : ∀ a, ‖a‖ < radius → ∀ V, frame a V = field V (riemannianExp I M x a)

omit [IsRiemannianManifold I M] [CompactSpace M] [I.Boundaryless] in
theorem normal_isometry (hu : IsNormalDomain I M x U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {y : M} (hy : y ∈ riemannianExp I M x '' U) :
    ∃ B : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y,
      ∀ V, B V = b.normalFrameExpansion (U:=U) y V := by
  let L : TangentSpace I x →ₗᵢ[ℝ] TangentSpace I y :=
    { toFun := b.normalFrameExpansion (U:=U) y
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      norm_map' := fun V => by
        have h := hu.inner_normalFrameExpansion_pair b hy V V
        rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }
  have hd := (TauCeti.finrank_tangentSpace (I:=I) x).trans
    (TauCeti.finrank_tangentSpace (I:=I) y).symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=L.toLinearMap) hd).mp L.injective
  exact ⟨LinearIsometryEquiv.ofSurjective L hs,fun _ => rfl⟩

omit [IsRiemannianManifold I M] [CompactSpace M] in
theorem normal_extension (hu : IsNormalDomain I M x U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (V : TangentSpace I x) :
    let Y := fun y => b.normalFrameExpansion (U:=U) y V
    ContMDiffAt I I.tangent ∞ (fun y : M => (⟨y,Y y⟩ : TangentBundle I M)) x ∧
    leviCivitaConnection I M Y x = 0 := by
  intro Y
  let e := normalOrthonormalFrame I M x U b
  let Z (i : ι) : ∀ y : M, TangentSpace I y := inner ℝ (b i) V • e i
  have he (i : ι) : ContMDiffAt I I.tangent ∞
      (fun y : M => (⟨y,e i y⟩ : TangentBundle I M)) x :=
    (hu.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt (hu.isOpen_image.mem_nhds hu.self_mem_image)
  have hz (i : ι) : ContMDiffAt I I.tangent ∞
      (fun y : M => (⟨y,Z i y⟩ : TangentBundle I M)) x :=
    (contMDiffAt_const (c:=inner ℝ (b i) V)).smul_totalSpace (he i)
  have eq : Y = ∑ i, Z i := by funext y; simp [Y,Z,e,OrthonormalBasis.normalFrameExpansion_apply]
  constructor
  · rw [eq]
    simp only [Finset.sum_apply]
    exact ContMDiffAt.sum_sectionAlong (V:=TangentSpace I) Finset.univ
      Z (contMDiffAt_id (x:=x)) (fun i _ => hz i)
  · rw [eq,covariantDerivative_sum (leviCivitaConnection I M).isCovariantDerivativeOnUniv
      (mem_univ x) (fun i _ => (hz i).mdifferentiableAt (by simp))]
    apply Finset.sum_eq_zero
    intro i _
    have h := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const
      (inner ℝ (b i) V) ((he i).mdifferentiableAt (by simp)) (mem_univ x)
    rw [show leviCivitaConnection I M (e i) x = 0 from
      hu.leviCivitaConnection_normalOrthonormalFrame_self b i,smul_zero] at h
    exact h

theorem normal_smooth (hu : IsNormalDomain I M x (ball 0 δ))
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (F : Frame (I:=I) x)
    (he : ∀ a, ‖a‖ < δ → ∀ V, F a V =
      b.normalFrameExpansion (U:=ball 0 δ) (riemannianExp I M x a) V)
    (hδ : 0 < δ) : SmoothFrame δ F := by
  constructor
  · intro V
    have hc := congrArg (fun y => (⟨y,b.normalFrameExpansion (U:=ball 0 δ) y V⟩ :
      TangentBundle I M)) (riemannianExp_zero (I:=I) x)
    simp only [hu.normalFrameExpansion_self] at hc
    simp only [lift,he 0 (by simpa using hδ)]
    exact hc
  intro a ha V
  have hy : riemannianExp I M x a ∈ riemannianExp I M x '' ball 0 δ :=
    mem_image_of_mem _ (by simpa using ha)
  have hf : ContMDiffAt 𝓘(ℝ,TangentSpace I x × TangentSpace I x) I ∞
      (fun z => riemannianExp I M x z.1) (a,V) :=
    (exp_smooth x a).comp (a,V) contDiffAt_fst.contMDiffAt
  let e := normalOrthonormalFrame I M x (ball 0 δ) b
  let Y (i : ι) (z : TangentSpace I x × TangentSpace I x) :=
    inner ℝ (b i) z.2 • e i (riemannianExp I M x z.1)
  have hs : ContMDiffAt 𝓘(ℝ,TangentSpace I x × TangentSpace I x) I.tangent ∞
      (fun z => (⟨riemannianExp I M x z.1,∑ i, Y i z⟩ : TangentBundle I M)) (a,V) := by
    refine ContMDiffAt.sum_sectionAlong (V:=TangentSpace I) Finset.univ Y hf ?_
    intro i _
    have hw := (hu.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
      (hu.isOpen_image.mem_nhds hy)
    have ht : ContDiffAt ℝ ∞ (fun z : TangentSpace I x × TangentSpace I x =>
        inner ℝ (b i) z.2) (a,V) := contDiffAt_const.inner ℝ contDiffAt_snd
    exact ht.contMDiffAt.smul_totalSpace (hw.comp (a,V) hf)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.norm.tendsto (a,V)).eventually (gt_mem_nhds ha)] with z hz
  simp only [lift,he z.1 hz,OrthonormalBasis.normalFrameExpansion_apply,Y,e]

theorem normal_exists (x : M) : Nonempty (Normal (I:=I) x) := by
  obtain ⟨δ,hδ,hu⟩ := exists_isNormalDomain_ball (I:=I) x
  obtain ⟨_,_,hf⟩ := uniform_frames (I:=I) (M:=M)
  obtain ⟨F,_⟩ := hf x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have ha (a : TangentSpace I x) (ha : ‖a‖ < δ) :
      riemannianExp I M x a ∈ riemannianExp I M x '' ball 0 δ :=
    mem_image_of_mem _ (by simpa using ha)
  let G : Frame (I:=I) x := fun a =>
    if h : ‖a‖ < δ then (normal_isometry hu b (ha a h)).choose else F a
  have he (a : TangentSpace I x) (h : ‖a‖ < δ) (V : TangentSpace I x) :
      G a V = b.normalFrameExpansion (U:=ball 0 δ) (riemannianExp I M x a) V := by
    simp only [G,dite_eq_left h]
    exact (normal_isometry hu b (ha a h)).choose_spec V
  refine ⟨⟨G,δ,hδ,normal_smooth hu b G he hδ,
    fun V y => b.normalFrameExpansion (U:=ball 0 δ) y V,
    fun V => hu.normalFrameExpansion_self b V,?_,?_,
    fun V => (normal_extension hu b V).2,he⟩⟩

  · intro V
    filter_upwards [hu.isOpen_image.mem_nhds hu.self_mem_image] with z hz
    simp only [OrthonormalBasis.normalFrameExpansion_apply]
    refine ContMDiffAt.sum_sectionAlong (F:=E) (V:=TangentSpace I) Finset.univ
      (fun i (y : M) => inner ℝ (b i) V • normalOrthonormalFrame I M x (ball 0 δ) b i y)
      (show ContMDiffAt I I ∞ id z from contMDiffAt_id) ?_
    intro i _
    exact (contMDiffAt_const (c:=inner ℝ (b i) V)).smul_totalSpace
      ((hu.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt (hu.isOpen_image.mem_nhds hz))
  · intro V
    filter_upwards [hu.isOpen_image.mem_nhds hu.self_mem_image] with y hy
    obtain ⟨B,hB⟩ := normal_isometry hu b hy
    rw [← hB,LinearIsometryEquiv.norm_map]

end MAKH.AB.Largest
