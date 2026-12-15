module

public import DiniEndpoint.ABUnitaryPatch
public import MAKH.OrbitTransportRaw
public import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-! The bilinear drift in local orthonormal coordinates. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB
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

def driftIn (J : EndField E M) (e : AtlasFrame I₀ M) (x : M) :
    W →L[ℝ] W →L[ℝ] W :=
  ((ContinuousLinearMap.compL ℝ W (TangentSpace I₀ x) W) ((e x).symm : _ →L[ℝ] _)).comp
    (((ContinuousLinearMap.compL ℝ W (TangentSpace I₀ x) (TangentSpace I₀ x)).flip
      (e x : _ →L[ℝ] _)).comp ((Orbit.rawMap J x).comp (e x : _ →L[ℝ] _)))

theorem driftIn_apply (J : EndField E M) (e : AtlasFrame I₀ M) (x : M) (v w : W) :
    e x (driftIn J e x v w) = TwoPoint.raw J x (e x v) (e x w) :=
  (e x).apply_symm_apply _

theorem driftIn_smooth (hJ : IsComplexField J) (hs : AtlasSmooth e U) (hx : x ∈ U) :
    ContMDiffAt I₀ 𝓘(ℝ,W →L[ℝ] W →L[ℝ] W) ∞ (driftIn J e) x := by
  apply TauCeti.contMDiffAt_clm_apply.mpr
  intro v
  apply TauCeti.contMDiffAt_clm_apply.mpr
  intro w
  let P := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (finrank ℝ E) => ℝ)).symm
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  let f (y : M) (i : Fin (finrank ℝ E)) :=
    ⟪TwoPoint.raw J y (e y v) (e y w),e y (b i)⟫
  have hu (a : W) : ContMDiffAt I₀ (I₀).tangent ∞
      (fun y => (⟨y,e y a⟩ : TangentBundle I₀ M)) x :=
    (hs x hx a).comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have hf : ContMDiffAt I₀ 𝓘(ℝ,Fin (finrank ℝ E) → ℝ) ∞ f x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    exact ContMDiffAt.inner_bundle (F:=E) (E:=TangentSpace I₀) (b:=id)
      (v:=fun y : M => TwoPoint.raw J y (e y v) (e y w))
      (w:=fun y => e y (b i)) (raw_smooth hJ (hu v) (hu w)) (hu _)
  have heq : (fun y => driftIn J e y v w) = P ∘ f := by
    funext y
    ext i
    change driftIn J e y v w i = f y i
    rw [← EuclideanSpace.inner_basisFun_real,← (e y).inner_map_map,driftIn_apply]
  rw [heq]
  exact P.contDiff.contDiffAt.contMDiffAt.comp x hf

end MAKH.AB
