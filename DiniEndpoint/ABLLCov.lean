module

public import DiniEndpoint.ABLLNormal
public import MAKH.GeoPathEstimate
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness

/-! Scalar and vector fields smooth near a point and their covariant derivatives. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology CovariantDerivative
open scoped ContDiff Manifold
namespace MAKH.AB.Cov

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}


structure Scalar (I : ModelWithCorners ℝ E H) (x : M) where
  val : M → ℝ
  smooth : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ val y

structure Field (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (x : M) where
  val : ∀ y : M, TangentSpace I y
  smooth : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞
    (fun z : M => (⟨z,val z⟩ : TangentBundle I M)) y

def Scalar.of_global {f : M → ℝ} (h : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) : Scalar I x :=
  ⟨f,Eventually.of_forall h⟩

def Scalar.atPoint (f : Scalar I x) {y : M} (h : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ) ∞ f.val z) :
    Scalar I y := ⟨f.val,h⟩

def Field.atPoint (X : Field I x) {y : M} (h : ∀ᶠ z in 𝓝 y, ContMDiffAt I I.tangent ∞
    (fun a : M => (⟨a,X.val a⟩ : TangentBundle I M)) z) : Field I y := ⟨X.val,h⟩

def diff (X : Field I x) (f : Scalar I x) : Scalar I x where
  val y := mvfderiv I f.val y (X.val y)
  smooth := by
    filter_upwards [f.smooth,X.smooth] with y hy hz
    exact (hy.contMDiffAt_mvfderiv_apply (p:=(⟨y,X.val y⟩ : TangentBundle I M))
      (m:=∞) (by simp)).comp y hz

def cov (X Y : Field I x) : Field I x where
  val y := leviCivitaConnection I M Y.val y (X.val y)
  smooth := by
    obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp (X.smooth.and Y.smooth)
    have hY : ContMDiffOn I I.tangent ∞
        (fun y : M => (⟨y,Y.val y⟩ : TangentBundle I M)) U :=
      fun y hy => (hU hy).2.contMDiffWithinAt
    have hX : ContMDiffOn I I.tangent ∞
        (fun y : M => (⟨y,X.val y⟩ : TangentBundle I M)) U :=
      fun y hy => (hU hy).1.contMDiffWithinAt
    have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have h := contMDiffOn_leviCivitaConnection (I:=I) (n:=∞) (m:=∞) (k:=∞)
      ho (by simp) (by simp) (by simpa using hY)
    exact Filter.Eventually.mono (p:=fun y => y ∈ U) (ho.mem_nhds hx) fun y hy =>
      (h.clm_bundle_apply hX).contMDiffAt (ho.mem_nhds hy)

def curvature (X Y Z : Field I x) : Field I x where
  val y := (leviCivitaConnection I M).curvatureTensor y (X.val y) (Y.val y) (Z.val y)
  smooth := by
    filter_upwards [X.smooth,Y.smooth,Z.smooth] with y hX hY hZ
    exact (leviCivitaConnection I M).contMDiffAt_curvatureTensor
      (f:=id) (n:=∞) (U:=X.val) (W:=Y.val) (σ:=Z.val) (by simp) hX hY hZ

def pairing (X Y : Field I x) : Scalar I x where
  val y := inner ℝ (X.val y) (Y.val y)
  smooth := by
    filter_upwards [X.smooth,Y.smooth] with y hX hY
    exact ContMDiffAt.inner_bundle (IB:=I) (F:=E) (E:=fun y : M => TangentSpace I y)
      (b:=id) hX hY

instance : Sub (Scalar I x) where
  sub f g := ⟨f.val - g.val,by
    filter_upwards [f.smooth,g.smooth] with y hf hg
    exact hf.sub hg⟩

instance : Add (Scalar I x) where
  add f g := ⟨f.val + g.val,by
    filter_upwards [f.smooth,g.smooth] with y hf hg
    exact hf.add hg⟩

omit [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem Field.md (X : Field I x) : MDifferentiableAt I I.tangent
    (fun z : M => (⟨z,X.val z⟩ : TangentBundle I M)) x :=
  X.smooth.self_of_nhds.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem Scalar.md (f : Scalar I x) : MDifferentiableAt I 𝓘(ℝ) f.val x :=
  f.smooth.self_of_nhds.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem diff_congr (X : Field I x) {f g : Scalar I x} (h : f.val =ᶠ[𝓝 x] g.val) :
    (diff X f).val x = (diff X g).val x := congrArg (fun a => a (X.val x)) (h.mvfderiv_eq (I:=I))

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem diff_sub (X : Field I x) (f g : Scalar I x) :
    (diff X (f-g)).val x = (diff X f).val x - (diff X g).val x := by
  change mvfderiv I (f.val-g.val) x (X.val x) = _
  rw [mvfderiv_sub f.md g.md,sub_apply]
  rfl

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem diff_add (X : Field I x) (f g : Scalar I x) :
    (diff X (f+g)).val x = (diff X f).val x + (diff X g).val x := by
  change mvfderiv I (f.val+g.val) x (X.val x) = _
  rw [mvfderiv_add f.md g.md,add_apply]
  rfl

theorem diff_pairing (X Y Z : Field I x) :
    (diff X (pairing Y Z)).val x =
      (pairing (cov X Y) Z).val x + (pairing Y (cov X Z)).val x :=
  (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X.val Y.md Z.md

theorem cov_commute (X Y Z : Field I x) :
    (curvature X Y Z).val x = (cov X (cov Y Z)).val x - (cov Y (cov X Z)).val x -
      ((cov (cov X Y) Z).val x - (cov (cov Y X) Z).val x) := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp (X.smooth.and (Y.smooth.and Z.smooth))
  have h := (leviCivitaConnection I M).curvatureTensor_apply_of_contMDiffOn x ho hx
    (X:=X.val) (Y:=Y.val) (σ:=Z.val)
    (fun _ hy => (hU hy).1.contMDiffWithinAt)
    (fun _ hy => (hU hy).2.1.contMDiffWithinAt)
    (fun _ hy => (hU hy).2.2.contMDiffWithinAt)
  have ht := (leviCivitaConnection I M).torsion_apply X.md Y.md
  rw [torsion_leviCivitaConnection_eq_zero] at ht
  have he : VectorField.mlieBracket I X.val Y.val x =
      leviCivitaConnection I M Y.val x (X.val x) -
      leviCivitaConnection I M X.val x (Y.val x) := (sub_eq_zero.mp ht.symm).symm
  rw [curvatureOperator_apply,he,map_sub] at h
  exact h

end MAKH.AB.Cov
