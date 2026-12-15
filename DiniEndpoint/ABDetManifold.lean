module

public import DiniEndpoint.ABDetFrame
public import DiniEndpoint.ABAUXSolve
public import DiniEndpoint.ABRescaleResponse
public import MAKH.GeoPathHessian

/-! The log-volume equation in a moving background-unitary frame. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB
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

def unitaryField (J : EndField E M) (ωg : TwoField E M) (u : M → ℝ) (x : M)
    (V : E → Fin n → E) (y : E) : Mat :=
  entries (inFrame J x y) (chartForm J ωg x u y) (V y)

structure DiagonalGauge (n : ℕ) (J : EndField E M) (ωg : TwoField E M)
    (u F : M → ℝ) (x : M) where
  V : E → Fin n → E
  g : Fin n → ℝ
  pos : ∀ i, 0 < g i
  smooth : ∀ i, ∀ᶠ t in 𝓝 (chartAt E x x), ContDiffAt ℝ ∞ (fun y => V y i) t
  norm : ∀ᶠ y in 𝓝 (chartAt E x x), entries (inFrame J x y) (inFrameForm ωg x y) (V y) = 1
  diag : unitaryField J ωg u x V (chartAt E x x) = diagonal (fun i => (g i : ℂ))
  regular : ContDiffAt ℝ ∞ (unitaryField J ωg u x V) (chartAt E x x)
  volume : ∀ᶠ y in 𝓝 (chartAt E x x), (unitaryField J ωg u x V y).PosDef ∧
    logD (unitaryField J ωg u x V y) = F ((chartAt E x).symm y)

omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] [CompactSpace M] [ConnectedSpace M] in
theorem chart_shift (J : EndField E M) (ωg : TwoField E M) (x : M) (u : M → ℝ) (c : ℝ) :
    chartForm J ωg x (fun p => u p-c) = chartForm J ωg x u := by
  have he : dc (inFrame J x) (localPotential E (fun p => u p-c) x) = dc (inFrame J x) (localPotential E u x) := by
    funext t
    simp only [dc,localPotential,Function.comp_def,fderiv_sub_const]
  ext y X Y
  simp only [chartForm,localForm_apply,complexHessian,type11,ddc,he]

theorem diagonal_gauge (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : Auxiliary.LogVolume n hw u F) (x : M) :
    Nonempty (DiagonalGauge n J ωg u F x) := by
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
  obtain ⟨v,hv⟩ := normalized_columns hd _ (frame_square hJ x hz) _ (center_skew hw x)
    (center_type hw x) (center_positive hw x)
  obtain ⟨W,hW,hW'⟩ := local_unitary hj' hb (by
    filter_upwards [hx] with y hy
    exact ⟨frame_square hJ x hy,form_skew hw x y,form_type hw x hy⟩) v hv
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
  refine ⟨⟨V,ha.isHermitian.eigenvalues,ha.eigenvalues_pos,hVe,hV',?_,field_smooth hj hf hV,?_⟩⟩
  · have he := ha.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    unfold unitaryField V chartForm
    rw [rotate_entries (frame_square hJ x hz) (localForm_type (frame_square hJ x hz) (form_type hw x hz))]
    exact he
  · filter_upwards [hx,hV'] with y hy hy'
    exact h y hy (V y) hy'



open Manifold TauCeti.Manifold

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {x : M} (P : DiagonalGauge n J ωg u F x)

def DiagonalGauge.curve (P : DiagonalGauge n J ωg u F x) (X : TangentSpace I₀ x) : ℝ → Mat :=
  unitaryField J ωg u x P.V ∘ (chartAt E x) ∘ maximalGeodesic I₀ M x X

omit [CompactSpace M] [ConnectedSpace M]

theorem DiagonalGauge.curve_spec (X : TangentSpace I₀ x) :
    ContDiffAt ℝ ∞ (P.curve X) 0 ∧
    P.curve X 0 = Matrix.diagonal (fun i => (P.g i : ℂ)) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), (P.curve X t).PosDef) ∧
    logD ∘ P.curve X =ᶠ[𝓝 0] F ∘ maximalGeodesic I₀ M x X := by
  let γ := maximalGeodesic I₀ M x X
  let Z := (chartAt E x) ∘ γ
  have hγ := GeoPath.geodesic_smooth X
  have h0 : γ 0 = x := maximalGeodesic_zero _ _
  have hz : Z 0 = chartAt E x x := by simp [Z,h0]
  have hm : γ 0 ∈ (chartAt E x).source := by rw [h0]; exact mem_chart_source E x
  have hc : ContMDiffAt I₀ I₀ ∞ (chartAt E x) (γ 0) :=
    (contMDiffOn_chart (I:=I₀) (n:=∞) (x:=x)).contMDiffAt ((chartAt E x).open_source.mem_nhds hm)
  have hZ : ContDiffAt ℝ ∞ Z 0 := contMDiffAt_iff_contDiffAt.mp (hc.comp 0 hγ)
  have hv := P.volume
  have ht := P.regular
  rw [← hz] at hv ht
  have h := hZ.continuousAt.eventually hv
  refine ⟨ht.comp 0 hZ,?_,h.mono (fun t ht => ht.1),?_⟩
  · change unitaryField J ωg u x P.V (Z 0) = _
    rw [hz,P.diag]
  · filter_upwards [h,hγ.continuousAt.eventually ((chartAt E x).open_source.mem_nhds hm)] with t he hs
    exact he.2.trans (congrArg F ((chartAt E x).left_inv hs))

/-- Differentiate the actual log-volume twice, including all moving-frame terms. -/
theorem DiagonalGauge.geodesic (hF : ContMDiff I₀ 𝓘(ℝ) 2 F)
    (X : TangentSpace I₀ x) {l : ℝ} (hl : 0 < l) :
    mvfderiv I₀ F x X = ∑ i, (P.g i)⁻¹ * (deriv (P.curve X) 0 i i).re ∧
    (∑ i, (P.g i)⁻¹ * (deriv (deriv (P.curve X)) 0 i i).re) =
      l * (∑ i, (P.g i)⁻¹ * G l (P.g i) P.g (deriv (P.curve X) 0 i)) + hessian I₀ F x X X := by
  obtain ⟨ha,h₀,hp,he⟩ := P.curve_spec X
  obtain ⟨h1,h2⟩ := curve_diagonal P.pos ha h₀ (hp.mono fun _ h => h.isHermitian) hl
  obtain ⟨h3,h4⟩ := GeoPath.along_geodesic hF X
  rw [he.deriv_eq,h3] at h1
  rw [he.deriv.deriv_eq,h4] at h2
  exact ⟨h1,h2⟩

end MAKH.AB
