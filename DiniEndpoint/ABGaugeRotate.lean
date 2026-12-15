module

public import DiniEndpoint.ABGaugeChart
public import DiniEndpoint.ABFrameBounds

/-! Constant rotations at any centre in the domain of a local frame. -/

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

theorem rotate_at (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : Auxiliary.LogVolume n hw u F) (x : M)
    (X : Fin n → Fld) (hop : IsOpen U) (hx' : x ∈ U)
    (hs' : ∀ i, SmoothOnField E U (X i))
    (hn : ∀ p ∈ U, entries (J p) (ωg p) (fun i => X i p) = 1) :
    ∃ (Q : DiagonalGauge n J ωg u F x) (C : unitary Mat),
      ∀ᶠ p in 𝓝 x, ∀ i, Q.X i p =
        ∑ k, (((C : Mat) k i).re • X k p + ((C : Mat) k i).im • J p (X k p)) := by
  obtain ⟨c,hs⟩ := Auxiliary.normalize hd hJ hu
  let z := chartAt E x x
  have ho : IsOpen (extChartAt I₀ x).target := by simpa [mfld_simps] using (chartAt E x).open_target
  have hz : z ∈ (extChartAt I₀ x).target := mem_extChartAt_target x
  have hx := ho.mem_nhds hz
  have hj := ho.contDiffOn_iff.mp (hJ.1 x) hz
  have hj' : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (inFrame J x) y := by
    filter_upwards [hx] with y hy
    exact ho.contDiffOn_iff.mp (hJ.1 x) hy
  have hb : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (inFrameForm ωg x) y := by
    filter_upwards [hx] with y hy
    exact ho.contDiffOn_iff.mp (hw.1 x) hy
  have hf : ContDiffAt ℝ ∞ (chartForm J ωg x u) z := by
    have huc : ContMDiff I₀ 𝓘(ℝ) ∞ (fun p => u p-c) := hu.1.sub contMDiff_const
    have ha := ho.contDiffOn_iff.mp ((solution_background hJ hw hw huc hs).1 x) hz
    rw [← chart_shift J ωg x u c]
    apply ha.congr_of_eventuallyEq
    filter_upwards [hx] with t ht
    exact (liftForms_chart hJ hs.1 ωg x ht).symm
  have h (y : E) (hy : y ∈ (extChartAt I₀ x).target) (v : Fin n → E)
      (hv : entries (inFrame J x y) (inFrameForm ωg x y) v = 1) :
      (chartMatrix J ωg x v u y).PosDef ∧
      logD (chartMatrix J ωg x v u y) = F ((chartAt E x).symm y) := by
    have hne : (entries (inFrame J x y) (inFrameForm ωg x y) v).det ≠ 0 := by rw [hv]; simp
    have hy' : y ∈ (chartAt E x).target := by simpa [mfld_simps] using hy
    have hs' := frame_square hJ x hy
    have ha := (change_equation hd _ hs' _ _
      (localForm_skew (form_skew hw x y)) (localForm_type hs' (form_type hw x hy))
      (local_positive hJ hs x hy) (form_skew hw x y) (form_type hw x hy)
      (inFrameForm_positive hw x hy) v hne 1).1
    have he := chart_logdet hd hJ hs hy' v hne
    unfold chartMatrix at he ⊢
    rw [chart_shift,hv] at he
    rw [← chart_shift J ωg x u c]
    exact ⟨ha,by rw [chart_shift]; simpa [logD] using he⟩
  obtain ⟨W,hW,hW',ht⟩ := in_coords X hop hx' hs' hn
  have ha := (h z hz (W z) hW'.self_of_nhds).1
  let C := ha.isHermitian.eigenvectorUnitary
  let V := fun y => rotate (inFrame J x y) (W y) C
  obtain ⟨hV,hV'⟩ := rotate_unitary hj (by
    filter_upwards [hx] with y hy
    exact ⟨frame_square hJ x hy,form_type hw x hy⟩) (fun i => (hW i).self_of_nhds) hW' C
  have hVe (i : Fin n) : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ (fun y => V y i) t := by
    filter_upwards [hj',eventually_all.mpr hW] with y hy hw'
    exact ContDiffAt.sum fun k _ => (contDiffAt_const.smul (hw' k)).add
      (contDiffAt_const.smul (hy.clm_apply (hw' k)))
  refine ⟨⟨V,ha.isHermitian.eigenvalues,ha.eigenvalues_pos,hVe,hV',?_,field_smooth hj hf hV,?_⟩,C,?_⟩
  · have he := ha.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    unfold unitaryField V chartForm
    rw [rotate_entries (frame_square hJ x hz) (localForm_type (frame_square hJ x hz) (form_type hw x hz))]
    exact he
  · filter_upwards [hx,hV'] with y hy hy'
    exact h y hy (V y) hy'

  · filter_upwards [ht,extChartAt_source_mem_nhds (I:=I₀) x] with p hp hpx i
    let a := extChartAt I₀ x
    have hh (k : Fin n) :
        chartTangent x (a p) (W (a p) k) = X k p := by
      have hu' := fromCoords_chart x (fun y => W y k) (a.map_source hpx)
      rw [a.left_inv hpx] at hu'
      exact hu'.symm.trans (hp k)
    have hf' := fromCoords_chart x (fun y => V y i) (a.map_source hpx)
    rw [a.left_inv hpx] at hf'
    refine hf'.trans ?_
    change chartTangent x (a p) (rotate (inFrame J x (a p)) (W (a p)) C i) = _
    rw [rotate,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_add,map_smul,map_smul,frame_intertwines J x (a.map_source hpx),hh k,
      a.left_inv hpx]

end MAKH.AB
