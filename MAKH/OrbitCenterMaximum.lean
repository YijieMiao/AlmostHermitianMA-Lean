module

public import MAKH.OrbitCenterFrame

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
  {m B r R ρ δ : ℝ} {F : Frame (I:=I) x}

/-- Compatibility of the penalty as a function of cost with the quadratic
gauge as a function of radius. -/
theorem penalty_radius (θ : ℝ → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    penalty θ P = gaugePsi θ 2 (√P) := by
  rw [penalty,gaugePsi,Real.sq_sqrt hP]

/-- The actual maximum equality on the central fibre. -/
theorem value (hF : Centered F)
    (hh : paperRatio (I:=I) φ (fun y => Real.exp (w y)) θ B x h = m)
    (hp : 0 < cost intervalLaw id B h) :
    (∫ z, endpoint φ F (0,h z) ∂intervalLaw) - base (I:=I) φ x 0 =
      m * Real.exp (base (I:=I) w x 0) * gaugePsi θ 2 (√(cost intervalLaw id B h)) := by
  rw [paperRatio,penalty_radius θ hp.le] at hh
  have he := (div_eq_iff (mul_pos (Real.exp_pos _)
    (gaugePsi_pos θ 2 (Real.sqrt_pos.mpr hp))).ne').mp hh
  simp only [endpoint_zero hF,base_zero,mul_assoc]
  exact he

omit [I.Boundaryless] in
/-- Pull arbitrary feasible displacements forward by the isometry on
each moving fibre. The inequality is valid even for a measurable test
at the closed radius, independently of the parametrization of the centre. -/
theorem compare (F : Frame (I:=I) x) (hd : δ ≤ ρ)
    (hm : IsGreatest (paperValues (I:=I) φ (fun y => Real.exp (w y)) θ B ρ) m)
    (X : TangentSpace I x) (g : ℝ → TangentSpace I x)
    (hg : AEStronglyMeasurable g intervalLaw) (hz : (∫ z, g z ∂intervalLaw) = 0)
    (hb : ∀ᵐ z ∂intervalLaw, ‖g z‖ ≤ δ) (hp : 0 < cost intervalLaw id B g) :
    (∫ z, endpoint φ F (X,g z) ∂intervalLaw) - base (I:=I) φ x X ≤
      m * Real.exp (base (I:=I) w x X) * gaugePsi θ 2 (√(cost intervalLaw id B g)) := by
  let y := riemannianExp I M x X
  obtain ⟨hu,hu',hu''⟩ := frame_feasible (F X) hg hz (hb.mono fun _ h => h.trans hd)
  have hcost := frame_cost (F X) g B
  have hv : paperRatio (I:=I) φ (fun z => Real.exp (w z)) θ B y (F X ∘ g) ≤ m :=
    hm.2 (show paperRatio (I:=I) φ (fun z => Real.exp (w z)) θ B y (F X ∘ g) ∈
      paperValues (I:=I) φ (fun z => Real.exp (w z)) θ B ρ from
      ⟨y,F X ∘ g,hu,hu',hu'',by rwa [hcost],rfl⟩)
  rw [paperRatio,hcost,penalty_radius θ hp.le] at hv
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos (Real.exp_pos _)
    (gaugePsi_pos θ 2 (Real.sqrt_pos.mpr hp)))).mp hv

/-- The two-point maximum in the original variables gives the full
variation inequality of §3.2 for every centered isometric frame. -/
theorem maximizes (hF : Centered F) (hd : δ ≤ ρ)
    (hm : IsGreatest (paperValues (I:=I) φ (fun y => Real.exp (w y)) θ B ρ) m)
    (hh : paperRatio (I:=I) φ (fun y => Real.exp (w y)) θ B x h = m)
    (hp : 0 < cost intervalLaw id B h) :
    Maximizes m δ B (base (I:=I) φ x) (base (I:=I) w x) (endpoint φ F) (gaugePsi θ 2) h := by
  refine ⟨value hF hh hp,?_⟩
  intro X _ g hg hz hb hcost
  exact compare F hd hm X g (law_int hg).aestronglyMeasurable hz
    (ae_segment.mono fun z hz => (hb z hz).le) hcost

end MAKH.OrbitCenter
