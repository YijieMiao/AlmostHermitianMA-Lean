module

public import DiniEndpoint.ABRestrict
public import DiniEndpoint.ABGraphCommute

/-! Identifying the coordinate expressions with the two intrinsic traces. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB.Lift
open Metric Manifold TauCeti.Manifold MAKH.Riemannian
open MAKH.Frozen MAKH.ABSharp MAKH.Strong MAKH.Chart MAKH.Intrinsic MAKH.CTW MAKH.AH

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {hw : IsPositiveForm J ωg}
  {F u : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ


local notation "Fld" => FrameField E M
variable {x : M} {U : Set M}



open Profile Paired OrbitCenter
local notation "Ix" => Fin n ⊕ Fin n
local notation "W" => FrameSpace E

variable {e : AtlasFrame 𝓘(ℝ,E) M}

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {r R C : ℝ}

variable {z X : TangentSpace 𝓘(ℝ,E) x} {v w : M → ℝ}
local notation "Tx" => TangentSpace I₀ x
open ContinuousLinearMap

def pull (e : AtlasFrame I₀ M) (x : M) (v : M → ℝ) :=
  base (I:=I₀) v x ∘ e x

def tilt (e : AtlasFrame I₀ M) (R : ℝ) (x : M) (z : TangentSpace I₀ x) : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x :=
  (e x : W →L[ℝ] TangentSpace I₀ x).comp ((swapJet (transition e R x) ((e x).symm z)).comp
    ((e x).symm : TangentSpace I₀ x →L[ℝ] W))

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem tilt_scale (e : AtlasFrame I₀ M) (R : ℝ) (z : Tx) (t : ℝ) :
    tilt e R x (t • z) = t • tilt e R x z := by
  ext a
  simp [tilt]

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem Patch.tilt_bound (h : Patch J R r C x e) (hr : 0 < r) (hC : 1 ≤ C) (z : Tx) :
    ‖tilt e R x z‖ ≤ 2*C*‖z‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro a
  simpa [tilt] using swapJet_bound h.change.regular hr ((e x).symm z) ((e x).symm a)

theorem pull_smooth (e : AtlasFrame I₀ M) (x : M) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) :
    ContDiff ℝ ∞ (pull e x v) :=
  (base_smooth hv x).comp (e x).toContinuousLinearEquiv.contDiff

theorem Patch.horizontal (h : Patch J R r C x e) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hz : ‖z‖ < r) (X : Tx) :
    let g := pull e x v ∘ transition e R x
    let a := (e x).symm z
    let U := dir (transition e R x) a ((e x).symm X)
    let f := fun y => endpoint (I:=I₀) (x:=x) v (based e x) (y,z+tilt e R x z y)
    fderiv ℝ g (0,a) U = fderiv ℝ f 0 X ∧
    Jet.d2 g (0,a) U U = Jet.d2 f 0 X X := by
  intro g a U f
  have ha : ‖((0:W),a)‖ < r := by simpa [a] using hz
  have hh : ContDiffAt ℝ 2 g (0,a) :=
    ((pull_smooth e x hv).contDiffAt.comp _ (h.change.regular.2 _ ha).1).of_le (by simp)
  let T := dir (transition e R x) a
  have he : (fun b => g ((0,a)+T b)) =ᶠ[𝓝 0] f ∘ e x := by
    have hc : Continuous (fun b => ((0:W),a)+T b) := by fun_prop
    have hm : ‖((0:W),a) + T 0‖ < r := by simpa using ha
    filter_upwards [hc.continuousAt.norm.eventually (gt_mem_nhds hm)] with b hb
    have he' := based_eq h.normal h.radius e x v _ hb
    change (base (I:=I₀) v x) (e x (transition e R x ((0,a)+T b))) = _
    rw [← he']
    simp [f,T,dir,tilt,a]
  obtain ⟨h₁,h₂⟩ := restrict hh he ((e x).symm X)
  have hs : ContDiffAt ℝ 2 f (e x 0) := by
    rw [map_zero]
    apply ContDiffAt.comp _ (g:= endpoint (I:=I₀) (x:=x) v (based e x))
      (f:=fun y => (y,z+tilt e R x z y))
    · exact (endpoint_smooth h.smooth hv 0 (by simpa using (norm_nonneg _).trans_lt hz) _).of_le (by simp)
    · exact contDiffAt_id.prodMk (contDiffAt_const.add (tilt e R x z).contDiff.contDiffAt)
  let L := (e x : W →L[ℝ] Tx)
  have hd : fderiv ℝ (f ∘ e x) 0 = (fderiv ℝ f (e x 0)).comp L :=
    ((hs.differentiableAt (by simp)).hasFDerivAt.comp 0 L.hasFDerivAt).fderiv
  rw [hd,ContinuousLinearMap.comp_apply] at h₁
  have hJ := d2_linear L hs ((e x).symm X) ((e x).symm X)
  refine ⟨h₁.trans ?_,h₂.trans (hJ.trans ?_)⟩ <;> simp [L]

theorem Patch.fiber (h : Patch J R r C x e) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hz : ‖z‖ < r) (X : W) :
    let g := pull e x v ∘ transition e R x
    let a := (e x).symm z
    let y := riemannianExp I₀ M x z
    fderiv ℝ g (a,0) (0,X) = mvfderiv I₀ v y (e y X) ∧
    Jet.d2 g (a,0) (0,X) (0,X) = hessian I₀ v y (e y X) (e y X) := by
  intro g a y
  have ha : ‖(a,(0:W))‖ < r := by simpa [a] using hz
  have hh : ContDiffAt ℝ 2 g (a,0) :=
    ((pull_smooth e x hv).contDiffAt.comp _ (h.change.regular.2 _ ha).1).of_le (by simp)
  let T := inr ℝ W W
  have he : (fun b => g ((a,0)+T b)) =ᶠ[𝓝 0] pull e y v := by
    have hc : Continuous (fun b => (a,(0:W))+T b) := by fun_prop
    have hm : ‖(a,(0:W)) + T 0‖ < r := by simpa using ha
    filter_upwards [hc.continuousAt.norm.eventually (gt_mem_nhds hm)] with b hb
    have he' := based_eq h.normal h.radius e x v _ hb
    change (base (I:=I₀) v x) (e x (transition e R x ((a,0)+T b))) = _
    rw [← he']
    have ha' : e x a = z := (e x).apply_symm_apply _
    rw [show (a,(0:W))+T b = (a,b) by simp [T]]
    change endpoint (I:=I₀) (x:=x) v (based e x) (e x a,e x b) = _
    rw [ha']
    simp [pull,endpoint,based,y,base]
  obtain ⟨h₁,h₂⟩ := restrict hh he X
  have hs : ContDiffAt ℝ 2 (base (I:=I₀) v y) (e y 0) :=
    (base_smooth hv y).contDiffAt.of_le (by simp)
  let L := (e y : W →L[ℝ] TangentSpace I₀ y)
  have hd : fderiv ℝ (pull e y v) 0 = (fderiv ℝ (base (I:=I₀) v y) (e y 0)).comp L :=
    ((hs.differentiableAt (by simp)).hasFDerivAt.comp 0 L.hasFDerivAt).fderiv
  rw [hd,ContinuousLinearMap.comp_apply,map_zero] at h₁
  have hJ := d2_linear L hs X X
  refine ⟨h₁.trans (central_jet hv y (e y X)).1,h₂.trans (hJ.trans ?_)⟩
  rw [map_zero]
  exact (central_jet hv y (e y X)).2

theorem Patch.row_eq (h : Patch J R r C x e) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hz : ‖z‖ < r) (P : DiagonalGauge n J ωg u F x) (i : Fin n) :
    let G := transition e R x
    let d := transported J e x
    let a := (e x).symm z
    let X := (e x).symm (P.col i)
    let Y := (e x).symm (J x (P.col i))
    let b := based e x
    row G d (pull e x v) a X Y =
      P.op (fun y => endpoint (I:=I₀) (x:=x) v b (y,z+tilt e R x z y)) i ∧
    face G d (pull e x v) a X Y = P.atRow b v z i := by
  intro G d a X Y b
  have hb : d 0 X X = (e x).symm (TwoPoint.raw J x (P.col i) (P.col i)) := by
    apply (e x).injective
    simp only [d,transported, out,map_zero,riemannianExp_zero,driftIn_apply,
      X,LinearIsometryEquiv.apply_symm_apply]
  let y := riemannianExp I₀ M x z
  have hb' : e y (d a X X) = TwoPoint.raw J y (b z (P.col i)) (b z (P.col i)) := by
    have he : out e x a = y := by simp [out,a,y]
    unfold d transported
    rw [he,driftIn_apply]
    rfl
  constructor
  · unfold row
    rw [hb]
    exact congrArg (· / (2:ℝ)) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (h.horizontal hv hz (P.col i)).2 (h.horizontal hv hz (J x (P.col i))).2)
      (h.horizontal hv hz (TwoPoint.raw J x (P.col i) (P.col i))).1)
  · unfold face
    have he := (h.fiber hv hz (d a X X)).1
    rw [hb'] at he
    exact congrArg (· / (2:ℝ)) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (h.fiber hv hz X).2 (h.fiber hv hz Y).2) he)

end MAKH.AB.Lift
