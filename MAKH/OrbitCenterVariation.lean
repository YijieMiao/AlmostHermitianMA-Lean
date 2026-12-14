module

public import MAKH.OrbitCenterData
public import MAKH.PairedPlane

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.OrbitCenter
open Profile Paired

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable {φ w : M → ℝ} {θ : ℝ → ℝ} {x : M} {h : ℝ → TangentSpace I x}
  {m B r p q L δ : ℝ} {F : Frame (I:=I) x} {ψ : ℝ → ℝ}

/-- The varied profile in the moving tangent space, not pulled back to
the initial tangent space. -/
def moved (F : Frame (I:=I) x) (h : ℝ → TangentSpace I x) (X : TangentSpace I x)
    (Z : ℝ → TangentSpace I x) (t : ℝ) :
    ℝ → TangentSpace I (riemannianExp I M x (t • X)) :=
  F (t • X) ∘ shift h Z t

omit [I.Boundaryless] in
/-- Both the mean and the complete variance-penalized cost are transported
exactly, including the least-squares linear coefficient. -/
theorem moved_constraints (F : Frame (I:=I) x) (hh : ContinuousOn h Paired.segment)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (B : ℝ) (X : TangentSpace I x)
    {Z : ℝ → TangentSpace I x} (hZ : ContinuousOn Z Paired.segment)
    (hZm : (∫ z,Z z ∂intervalLaw) = 0) (t : ℝ) :
    ContinuousOn (moved F h X Z t) Paired.segment ∧
    (∫ z,moved F h X Z t z ∂intervalLaw) = 0 ∧
    coeff intervalLaw id (moved F h X Z t) = F (t • X) (coeff intervalLaw id (shift h Z t)) ∧
    cost intervalLaw id B (moved F h X Z t) =
      cost intervalLaw id B h + 2*t*pair B h Z + t^2*cost intervalLaw id B Z := by
  refine ⟨(F (t • X)).continuous.comp_continuousOn (cont_shift hh hZ t),?_,
    frame_coeff _ _,(frame_cost _ _ _).trans (cost_shift hh hZ B t)⟩
  simp only [moved,Function.comp_apply,frame_mean,mean_shift hh hZ hz hZm,map_zero]

omit [I.Boundaryless] in
/-- A two-sided interval of parameters on which all constraints are
inactive or preserved exactly, with no normalization on the test field. -/
theorem moved_feasible (F : Frame (I:=I) x)
    (hd : 0 < δ) (hh : ContinuousOn h Paired.segment)
    (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ δ/2)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hp : 0 < cost intervalLaw id B h)
    (X : TangentSpace I x) {Z : ℝ → TangentSpace I x}
    (hZ : ContinuousOn Z Paired.segment) (hZm : (∫ z,Z z ∂intervalLaw) = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖t • X‖ < δ ∧ ContinuousOn (moved F h X Z t) Paired.segment ∧
      (∫ z,moved F h X Z t z ∂intervalLaw) = 0 ∧
      (∀ z ∈ Paired.segment, ‖moved F h X Z t z‖ < δ) ∧
      0 < cost intervalLaw id B (moved F h X Z t) := by
  obtain ⟨a,ha,ha'⟩ := feasible_rectangle hd hb hZ X
  let P := fun t => cost intervalLaw id B h + 2*t*pair B h Z + t^2*cost intervalLaw id B Z
  have hc : ContinuousAt P (0:ℝ) := by unfold P; fun_prop
  have hpos : 0 < P 0 := by simpa [P] using hp
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr ha) ha,hc.eventually (lt_mem_nhds hpos)]
    with t ht ht'
  obtain ⟨hX,hv⟩ := ha' t ht
  obtain ⟨h₁,h₂,_,h₃⟩ := moved_constraints F hh hz B X hZ hZm t
  refine ⟨hX,h₁,h₂,fun z h => ?_,h₃.symm ▸ ht'⟩
  simpa only [moved,Function.comp_apply,LinearIsometryEquiv.norm_map] using hv z h

/-- The deficit (3.7) in intrinsic variables, with the actual cost at
the varied centre and the actual endpoint potential. -/
def varied (m B : ℝ) (φ w : M → ℝ) (ψ : ℝ → ℝ) (F : Frame (I:=I) x)
    (h : ℝ → TangentSpace I x) (X : TangentSpace I x) (Z : ℝ → TangentSpace I x) (t : ℝ) :=
  let y := riemannianExp I M x (t • X)
  let v := moved F h X Z t
  m * Real.exp (w y) * ψ (√(cost intervalLaw id B v)) -
    (∫ z, φ (riemannianExp I M y (v z)) ∂intervalLaw) + φ y

omit [I.Boundaryless] in
theorem varied_eq (X : TangentSpace I x) (Z : ℝ → TangentSpace I x) :
    varied m B φ w ψ F h X Z =
    deficit m B (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) ψ h X Z := by
  funext t
  have hz (z : ℝ) :
      affinePath (fun z => (0,h z)) (fun z => (X,Z z)) (t,z) = (t • X,shift h Z t z) := by
    simp [affinePath,shift]
  simp only [varied,moved,frame_cost,deficit,weighted,radius,along,Paired.average,hz]
  exact sub_add_eq_add_sub _ _ _

omit [I.Boundaryless] in
/-- The first derivative exists on a full neighborhood. In particular
stationarity will be an actual derivative statement. -/
theorem varied_differentiable
    (hd : Data m δ B r p q L (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) ψ h)
    (X : TangentSpace I x) {Z : ℝ → TangentSpace I x} (hZ : ContinuousOn Z Paired.segment) :
    ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ (varied m B φ w ψ F h X Z) t := by
  rw [varied_eq]
  obtain ⟨hδ,hh,hb,_,hr,hc,hw,hu,hU,hψ,hpos,hp,hq,_⟩ := hd
  obtain ⟨a,ha,ha'⟩ := feasible_rectangle hδ hb hZ X
  let y := fun z => ((0 : TangentSpace I x),h z)
  let Y := fun z => (X,Z z)
  have hy : ContinuousOn y Paired.segment := continuousOn_const.prodMk hh
  have hY : ContinuousOn Y Paired.segment := continuousOn_const.prodMk hZ
  have hct : ∀ b ∈ Icc (-a) a ×ˢ Paired.segment,
      ContDiffAt ℝ 2 (endpoint φ F) (affinePath y Y b) := by
    intro b h
    obtain ⟨hx,hv⟩ := ha' b.1 h.1
    simp only [affinePath,y,Y,Prod.smul_mk,Prod.mk_add_mk,zero_add]
    exact hU _ hx _ (hv b.2 h.2)
  have hi := (average_hessian hy hY ha hct).1
  have hg := (weighted_second hh hZ hr hc (along_derivatives hw X).1 hψ hpos hp hq m).1
  have hu' := (along_derivatives hu X).1
  filter_upwards [hi,hg.eventually (by simp),hu'.eventually (by simp)] with t ht ht' ht''
  exact ((ht'.differentiableAt (by decide)).add (ht''.differentiableAt (by decide))).sub ht

omit [I.Boundaryless] in
/-- On every admissible line the true deficit vanishes to first order
and has second derivative exactly Q. The local minimum is two-sided. -/
theorem second_variation
    (hd : Data m δ B r p q L (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) ψ h)
    (hm : Maximizes m δ B (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) ψ h)
    (X : TangentSpace I x) {Z : ℝ → TangentSpace I x}
    (hZ : ContinuousOn Z Paired.segment) (hZm : (∫ z,Z z ∂intervalLaw) = 0) :
    let f := varied m B φ w ψ F h X Z
    let A := Q B r p q L (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) h X Z
    f 0 = 0 ∧ IsLocalMin f 0 ∧ ContinuousAt f 0 ∧ HasDerivAt f 0 0 ∧
      HasDerivAt (deriv f) A 0 ∧ 0 ≤ A := by
  have hder := (varied_differentiable hd X hZ).self_of_nhds.hasDerivAt
  rw [varied_eq] at hder ⊢
  have hd₀ := hd
  obtain ⟨hδ,hh,hb,hz,hr,hs,_⟩ := hd₀
  have hp : 0 < cost intervalLaw id B h := by rw [hs]; positivity
  have hmin := deficit_min hδ hh hb hz hp hm X hZ hZm
  have hdiff := deficit_hessian hd X hZ
  rw [hmin.deriv_eq_zero] at hder
  refine ⟨?_,hmin,hdiff.1,hder,hdiff.2,Q_nonneg hd hm X hZ hZm⟩
  have he : shift h Z 0 = h := by ext; simp [shift]
  simp only [deficit,weighted,radius,along,Paired.average,affinePath,zero_smul,add_zero,he]
  linarith only [hm.1]

end MAKH.OrbitCenter
