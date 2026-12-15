module

public import DiniEndpoint.ABDetFields
public import DiniEndpoint.ABFrameBounds

/-! Passing from one smooth reference frame to the preferred chart at a moving centre. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB
open Manifold TauCeti.Manifold MAKH.Riemannian
open MAKH.Frozen MAKH.ABSharp MAKH.Strong MAKH.Chart MAKH.Intrinsic MAKH.CTW MAKH.AH

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {hw : IsPositiveForm J ωg}
  {F u : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

local notation "Fld" => FrameField E M
variable {x : M} {U : Set M}

omit [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ E] in
theorem DiagonalGauge.intrinsic_norm (Q : DiagonalGauge n J ωg u F x) :
    ∀ᶠ p in 𝓝 x, entries (J p) (ωg p) (fun i => Q.X i p) = 1 := by
  let a := extChartAt I₀ x
  have he : ∀ᶠ y in 𝓝 (a x), entries (J (a.symm y)) (ωg (a.symm y))
      (fun i => Q.X i (a.symm y)) = 1 := by
    filter_upwards [extChartAt_target_mem_nhds (I:=I₀) x,Q.norm] with y hy h
    rw [← h]
    ext i j
    simp only [a,entries,Matrix.of_apply,DiagonalGauge.X,fromCoords_chart x _ hy,
      inFrameForm,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,
      frame_intertwines J x hy]
  filter_upwards [extChartAt_source_mem_nhds (I:=I₀) x,
    (continuousAt_extChartAt (I:=I₀) x).eventually he] with y hy hh
  rwa [a.left_inv hy] at hh

omit [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ E] in
theorem in_coords (X : Fin n → Fld) (ho : IsOpen U) (hx : x ∈ U)
    (hs : ∀ i, SmoothOnField E U (X i))
    (hn : ∀ p ∈ U, entries (J p) (ωg p) (fun i => X i p) = 1) :
    ∃ W : E → Fin n → E,
      (∀ i, ∀ᶠ z in 𝓝 (chartAt E x x), ContDiffAt ℝ ∞ (fun y => W y i) z) ∧
      (∀ᶠ z in 𝓝 (chartAt E x x), entries (inFrame J x z) (inFrameForm ωg x z) (W z) = 1) ∧
      ∀ᶠ p in 𝓝 x, ∀ i, fromCoords x (fun y => W y i) p = X i p := by
  let a := extChartAt I₀ x
  let τ := trivializationAt E (TangentSpace I₀) x
  let W (z : E) (i : Fin n) := (τ (⟨a.symm z,X i (a.symm z)⟩ : TangentBundle I₀ M)).2
  have hh : ∀ᶠ z in 𝓝 (a x), a.symm z ∈ U :=
    (continuousAt_extChartAt_symm (I:=I₀) x).eventually (ho.mem_nhds
      (by rwa [a.left_inv (mem_extChartAt_source x)]))
  have he {z : E} (hz : z ∈ a.target) (i : Fin n) :
      chartTangent x z (W z i) = X i (a.symm z) := by
    have h := GeoPath.chart_recovers x (a.map_target hz) (X i (a.symm z))
    have ht : a.symm z ∈ τ.baseSet := by simpa [τ,a] using a.map_target hz
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht,a.right_inv hz] at h
    exact h
  refine ⟨W,?_,?_,?_⟩
  · intro i
    filter_upwards [extChartAt_target_mem_nhds (I:=I₀) x,hh] with z hz hu
    have hi := hs i
    unfold SmoothOnField at hi
    have hq := (hi.contMDiffAt (ho.mem_nhds hu)).comp z
      ((contMDiffOn_extChartAt_symm (I:=I₀) (n:=∞) x).contMDiffAt (extChartAt_target_mem_nhds' hz))
    have ht : (⟨a.symm z,X i (a.symm z)⟩ : TangentBundle I₀ M) ∈ τ.source := by
      rw [τ.mem_source]
      simpa [τ,a] using a.map_target hz
    exact ((τ.contMDiffAt (IB:=I₀) ht).comp z hq).snd.contDiffAt
  · filter_upwards [extChartAt_target_mem_nhds (I:=I₀) x,hh] with z hz hu
    rw [← hn _ hu]
    ext i j
    simp only [entries,Matrix.of_apply,inFrameForm,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,frame_intertwines J x hz,he hz]
    rfl
  · filter_upwards [extChartAt_source_mem_nhds (I:=I₀) x] with p hp i
    have h := (fromCoords_chart x (fun y => W y i) (a.map_source hp)).trans
      (he (a.map_source hp) i)
    rwa [a.left_inv hp] at h

end MAKH.AB
