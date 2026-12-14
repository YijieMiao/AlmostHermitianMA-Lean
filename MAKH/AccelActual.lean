module
public import MAKH.AccelOrbit
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000



def endpoint (x : M) (X : TangentSpace I₀ x)
    (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t))
    (v H : TangentSpace I₀ x) (s : ℝ) : M :=
  riemannianExp I₀ M (maximalGeodesic I₀ M x X s) (P s (v+s • H))

theorem geom_read (p : M) {y : M} (hy : y ∈ (extChartAt I₀ p).source)
    (V : TangentSpace I₀ y) :
    geom E p (extChartAt I₀ p y,
      (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ y V) =
    riemannianExp I₀ M y V := by
  let e := trivializationAt E (TangentSpace I₀) p
  have ht : y ∈ e.baseSet := by simpa [e] using hy
  unfold geom
  dsimp only
  rw [(extChartAt I₀ p).left_inv hy,e.symmL_continuousLinearMapAt ht]

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]

/-- The actual endpoint acceleration, with no assumed expansion. -/
theorem actual {x : M} {X : TangentSpace I₀ x}
  {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (p : M) (hx : x ∈ (extChartAt I₀ p).source)
    (hp : Radial (x:=x) X P) (V H : TangentSpace I₀ x)
    (hy : riemannianExp I₀ M x V ∈ (extChartAt I₀ p).source) :
    let y := endpoint x X P V H
    ContMDiffAt 𝓘(ℝ) I₀ ∞ y 0 ∧ y 0 = riemannianExp I₀ M x V ∧
    (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (y 0) (acceleration (leviCivitaConnection I₀ M) y 0) =
      form (extChartAt I₀ p ∘ geom E p) (coeff E p)
        ((extChartAt I₀ p x,(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x V),(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x X,(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x H) := by
  intro y
  let γ := maximalGeodesic I₀ M x X
  let a := extChartAt I₀ p
  let c := a ∘ γ
  let v := sectionCoord ℝ (F:=E) (V:=TangentSpace I₀) γ (fun s => P s V) p
  let h := sectionCoord ℝ (F:=E) (V:=TangentSpace I₀) γ (fun s => P s H) p
  let w := data c v h
  have hγ := geodesic_smooth X
  have h0 : γ 0 ∈ a.source := by simpa [γ,maximalGeodesic_zero,a] using hx
  have hc : ContDiffAt ℝ ∞ c 0 :=
    ((contMDiffAt_extChartAt' (by simpa [a,γ] using h0)).comp 0 hγ).contDiffAt
  obtain ⟨hv,hvs,hv'⟩ := radial_coords p hx hp V
  obtain ⟨hh,hhs,hh'⟩ := radial_coords p hx hp H
  have hw : ContDiffAt ℝ ∞ w 0 :=
    hc.prodMk (hvs.add (contDiffAt_id.smul hhs))
  have hc0 : c 0 = a x := by simp [c,γ,maximalGeodesic_zero]
  have hw0 : w 0 = (a x,(trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x V) := by
    unfold w data
    rw [hc0,zero_smul,add_zero];exact congrArg (Prod.mk (a x)) hv
  have hyw : y =ᶠ[𝓝 (0:ℝ)] geom E p ∘ w := by
    filter_upwards [hγ.continuousAt.eventually
      ((isOpen_extChartAt_source (I:=I₀) p).mem_nhds h0)] with t ht
    unfold w data v h
    simp only [Function.comp_apply,sectionCoord_apply]
    exact (geom_read p ht (P t (V+t • H)) |>.symm).trans (by
      rw [map_add,map_smul,map_add,map_smul];rfl)
  have hb : (w 0).1 ∈ a.target := by rw [hw0]; exact a.map_source hx
  have gy : geom E p (w 0) = riemannianExp I₀ M x V := by rw [hw0];exact geom_read p hx V
  have hy0 : y 0 = riemannianExp I₀ M x V := hyw.self_of_nhds.trans gy
  have hgy := (geom_smooth p hb).comp 0 hw.contMDiffAt
  have hs := hgy.congr_of_eventuallyEq hyw
  refine ⟨hs,hy0,?_⟩
  have hcc : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ c t :=
    ((hc.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt one_ne_zero
  have ha : HasDerivAt (deriv c)
      (-coeff E p (c 0) (deriv c 0) (deriv c 0)) 0 := by
    obtain ⟨h1,h2⟩ := geodesic_jet p hx X
    rw [hc0,h1,← h2]
    exact ((hc.derivWithin (m:=1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  obtain ⟨hw',hw1,hw2⟩ := path_jet (coeff_smooth p (a.map_source h0)) hcc ha hv' hh'
  have hf := exp_smooth p hb (by rw [gy];exact hy)
  have hy1 := ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hw1).deriv
  have hy2 := (second_chain hf hw' hw1 hw2).deriv
  have hac := read_acceleration p hs (hy0 ▸ hy)
  dsimp only at hac
  rw [hac]
  have he : a ∘ y =ᶠ[𝓝 (0:ℝ)] (a ∘ geom E p) ∘ w := hyw.fun_comp a
  rw [he.deriv.deriv_eq,he.deriv_eq,he.self_of_nhds,hy1,hy2]
  simp only [Function.comp_apply] at *
  rw [show w 0 = _ from hw0]
  rw [hv,hh,hc0,(geodesic_jet p hx X).1]
  rfl

end MAKH.Accel
