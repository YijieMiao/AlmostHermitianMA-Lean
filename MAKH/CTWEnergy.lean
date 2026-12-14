module

public import MAKH.CTWSolveRegular
public import TauCeti.Analysis.PDE.EnergyForm.Continuity

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti.PDE
open scoped ContDiff ENNReal

namespace MAKH.CTW

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "F₀" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

omit [DecidableEq d] in
/-- The drift compensating the derivative of the principal coefficient in a
divergence expression is smooth wherever the original coefficients are. -/
theorem energy_drift_smooth {Ω : Opens F₀} (a : F₀ → Matrix d d ℝ) (b : F₀ → F₀)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x =>
      (∑ j, (∑ i, fderiv ℝ (fun z => a z i j) x (e i)) • e j) - b x) Ω := by
  apply ContDiffOn.sub _ hb
  apply ContDiffOn.sum
  intro j _
  have hj : ContDiffOn ℝ ∞ (fun x => ∑ i, fderiv ℝ (fun z => a z i j) x (e i)) Ω := by
    apply ContDiffOn.sum
    intro i _
    exact ((ha i j).fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
  exact hj.smul (contDiffOn_const (c := e j))

/-- Compactness of the base times the unit sphere gives a uniform positive
lower bound even when no eigenvalue formula is available. The upper bound
uses the operator norm of the associated bilinear form. -/
theorem energy_elliptic_compact {K : Set F₀} (hK : IsCompact K)
    (a : F₀ → Matrix d d ℝ) (ha : ContinuousOn a K) (hp : ∀ x ∈ K, (a x).PosDef) :
    ∃ lo hi : ℝ, UniformlyEllipticOn K a lo hi := by
  let B := fun x => matrixBilinearForm (a x)
  have hb : ContinuousOn B K := continuous_matrixBilinearForm.comp_continuousOn ha
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := B) hb
  let S := K ×ˢ sphere (0:F₀) 1
  have hs : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn (fun p : F₀ × F₀ => B p.1 p.2 p.2) S := by
    have h1 : ContinuousOn (fun p : F₀ × F₀ => B p.1) S :=
      hb.comp continuous_fst.continuousOn (fun _ h => h.1)
    exact (h1.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  have hpos (p : F₀ × F₀) (h : p ∈ S) : 0 < B p.1 p.2 p.2 := by
    have hn : p.2.ofLp ≠ 0 := by
      intro hz
      have hzero : p.2 = 0 := by ext i; exact congrFun hz i
      have hnorm : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp h.2
      simp [hzero] at hnorm
    simpa only [B,matrixBilinearForm_apply,star_trivial] using
      (hp p.1 h.1).dotProduct_mulVec_pos hn
  obtain ⟨lo,hlo,hlow⟩ := hs.exists_forall_le' hcont hpos
  refine ⟨lo,max lo C,uniformlyEllipticOn_iff.mpr ⟨hlo,le_max_left _ _,?_⟩⟩
  intro x hx
  constructor
  · intro v
    rw [Matrix.toQuadraticForm'_apply,← matrixBilinearForm_apply]
    change lo * ‖v‖^2 ≤ B x v v
    by_cases hv : v = 0
    · simp [hv]
    have hn := norm_pos_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ sphere (0:F₀) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simp [w,norm_smul,hn.ne']
    have hl : lo ≤ B x w w := hlow (x,w) ⟨hx,hw⟩
    unfold w at hl
    simp only [map_smul,_root_.smul_apply,smul_eq_mul] at hl
    field_simp at hl
    exact hl
  · intro v w
    rw [← matrixBilinearForm_apply,← Real.norm_eq_abs]
    exact ((B x).le_opNorm₂ v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hC x hx).trans (le_max_right _ _)) (norm_nonneg _)) (norm_nonneg _))

omit [DecidableEq d] in
private theorem energy_memLp {Y : Type*} [NormedAddCommGroup Y]
    {x : F₀} {r : ℝ} {g : F₀ → Y} (hg : ContinuousOn g (closedBall x r))
    (p : ℝ≥0∞) : MemLp g p (volume.restrict (ball x r)) := by
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hg
  exact MemLp.of_bound ((hg.mono ball_subset_closedBall).aestronglyMeasurable
    measurableSet_ball) C ((ae_restrict_mem measurableSet_ball).mono
      (fun y hy => hC y (ball_subset_closedBall hy)))

set_option maxHeartbeats 700000 in
/-- Choose one smaller open ball for all coefficient, integrability and
ellipticity bounds. No global boundedness on the original chart is used. -/
theorem local_energy_bounds {Ω : Opens F₀} {x : F₀} (hx : x ∈ Ω)
    (a : F₀ → Matrix d d ℝ) (β : F₀ → F₀) (c f : F₀ → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) (hβ : ContDiffOn ℝ ∞ β Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hp : ∀ x ∈ Ω, (a x).PosDef) :
    ∃ (V : Opens F₀) (lo hi : ℝ), V ≤ Ω ∧ x ∈ V ∧ UniformlyEllipticOn (V : Set _) a lo hi ∧
      MemLp (fun x => energyIntegrand (a x) (β x) (c x)) ⊤ (volume.restrict (V : Set _)) ∧
      MemLp f 2 (volume.restrict (V : Set _)) := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let V : Opens F₀ := ⟨ball x r,isOpen_ball⟩
  have hca : ContinuousOn a Ω := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_matrix fun i j =>
      continuousOn_iff_continuous_domRestrict.mp (ha i j).continuousOn
  obtain ⟨lo,hi,hE⟩ := energy_elliptic_compact (isCompact_closedBall x r)
    a (hca.mono hsub) (fun z hz => hp z (hsub hz))
  obtain ⟨hlo,hhi,hell⟩ := uniformlyEllipticOn_iff.mp hE
  exact ⟨V,lo,hi,ball_subset_closedBall.trans hsub,mem_ball_self hr,
    uniformlyEllipticOn_iff.mpr ⟨hlo,hhi,fun _ hz => hell (ball_subset_closedBall hz)⟩,
    energy_memLp (Y := (ℝ × F₀) →L[ℝ] (ℝ × F₀) →L[ℝ] ℝ) ((hca.energyIntegrand hβ.continuousOn hc.continuousOn).mono hsub) _,
    energy_memLp (hf.continuousOn.mono hsub) _⟩

end MAKH.CTW
