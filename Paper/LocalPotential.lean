module
public import Paper.LocalClosed
public import Paper.DolbeaultDirections
public import Paper.CauchyGreen

/-! Recover local real Kähler potentials from the solution of a single directional
Cauchy–Green problem. Only the scalar directional operator is required here. -/
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Set Filter Topology Metric
open MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Strong MAKH.PaperOne
open scoped Manifold ContDiff
namespace MAKH.LocalPotential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {j : E →L[ℝ] E} {x p : E} {R : ℝ} {n : ℕ}
  {β : E → E →L[ℝ] E →L[ℝ] ℝ} {α : E → E →L[ℝ] ℝ}
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 120000

def barPart (j : E →L[ℝ] E) (α : E → E →L[ℝ] ℝ) (V x : E) : ℂ :=
  (α x V : ℂ) + Complex.I * (α x (j V) : ℂ)

theorem bar_smooth (V : E) (ha : ContDiffAt ℝ ∞ α x) :
    ContDiffAt ℝ ∞ (barPart j α V) x := by
  have h (W : E) := Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (ha.clm_apply (contDiffAt_const (c:=W)))
  exact (h V).add (contDiffAt_const.mul (h (j V)))

theorem bar_derivative (V W : E) (ha : ContDiffAt ℝ ∞ α x) :
    fderiv ℝ (barPart j α V) x W =
    (fderiv ℝ α x W V : ℂ) + Complex.I * (fderiv ℝ α x W (j V) : ℂ) := by
  have h (Z : E) := Complex.ofRealCLM.hasFDerivAt.comp x
    ((ha.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const Z x))
  erw [((h V).add ((h (j V)).const_smul Complex.I)).fderiv]
  simp

theorem compatible (ha : ContDiffAt ℝ ∞ α x)
    (hβ : ∀ V W, fderiv ℝ α x V W - fderiv ℝ α x W V = β x V W)
    (ht : ∀ V W, β x (j V) (j W) = β x V W)
    (hj : ∀ X, j (j X) = -X) (V W : E) :
    Dbar j W (barPart j α V) x = Dbar j V (barPart j α W) x := by
  have h1 : β x (j W) V = -β x W (j V) := by
    have h := ht W (j V)
    rw [hj,map_neg] at h
    linarith only [h]
  rw [Dbar,Dbar,bar_derivative _ _ ha,bar_derivative _ _ ha,bar_derivative _ _ ha,
    bar_derivative _ _ ha]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im]
    linarith only [hβ W V,hβ (j W) (j V),ht W V]
  · simp [Complex.mul_re,Complex.mul_im]
    linarith only [hβ W (j V),hβ (j W) V,h1]

theorem recover_dc {u : E → ℂ} {W : Fin n → E}
    (hj : ∀ V, j (j V) = -V) (hw : BT.SpansComplex j W)
    (hu : ContDiff ℝ ∞ u)
    (h : ∀ i, Dbar j (W i) u x = barPart j α (W i) x) :
    Chart.dc (fun _ => j) (fun y => 2 * (u y).im) x =
      (2:ℝ) • (α x - fderiv ℝ (fun y => (u y).re) x) := by
  let L : E →L[ℝ] ℝ := Complex.reCLM.comp (fderiv ℝ u x) -
    Complex.imCLM.comp ((fderiv ℝ u x).comp j) - α x
  have h₁ (i) : L (W i) = 0 := by
    have h' := congrArg Complex.re (h i)
    simp [barPart,Dbar,Complex.mul_re] at h'
    simp [L]
    linarith only [h']
  have h₂ (i) : L (j (W i)) = 0 := by
    have h' := congrArg Complex.im (h i)
    simp [barPart,Dbar,Complex.mul_im] at h'
    simp [L,hj]
    linarith only [h']
  have hzero (X : E) : L X = 0 := by
    obtain ⟨a,rfl⟩ := hw X
    simp [BT.realize,map_sum,h₁,h₂]
  ext X
  have hd := (hu.differentiable (by simp) x).hasFDerivAt
  have him := (Complex.imCLM.hasFDerivAt.comp x hd).const_smul (2:ℝ)
  have hre := Complex.reCLM.hasFDerivAt.comp x hd
  unfold Chart.dc
  erw [him.fderiv,hre.fderiv]
  have hx := hzero X
  simp [L] at hx
  simp
  linarith only [hx]

theorem recover_potential {u : E → ℂ}
    (hu : ContDiff ℝ ∞ u) (ha : ContDiffAt ℝ ∞ α x)
    (he : ∀ᶠ z in 𝓝 x, Chart.dc (fun _ => j) (fun y => 2 * (u y).im) z =
      (2:ℝ) • (α z - fderiv ℝ (fun y => (u y).re) z))
    (hβ : ∀ V W, fderiv ℝ α x V W - fderiv ℝ α x W V = β x V W)
    (ht : ∀ V W, β x (j V) (j W) = β x V W) (V W : E) :
    Chart.complexHessian (fun _ => j) (fun y => 2 * (u y).im) x V W = β x V W := by
  let a := fun y => (u y).re
  have ha' : ContDiffAt ℝ ∞ a x := (Complex.reCLM.contDiff.comp hu).contDiffAt
  have hd := (ha'.fderiv_right (m:=1) (by simp)).differentiableAt_one
  have hm := ha'.isSymmSndFDerivAt (by simp)
  have he' : Chart.dc (fun _ => j) (fun y => 2 * (u y).im) =ᶠ[𝓝 x]
      fun z => (2:ℝ) • (α z - fderiv ℝ a z) := he
  have hd' := ((ha.differentiableAt (by simp)).hasFDerivAt.sub hd.hasFDerivAt).const_smul (2:ℝ)
  have heq (X Y : E) : Chart.ddc (fun _ => j) (fun y => 2 * (u y).im) x X Y =
      2*β x X Y := by
    rw [Chart.ddc,he'.fderiv_eq]
    erw [hd'.fderiv]
    simp only [smul_apply,sub_apply,smul_eq_mul]
    linarith only [hβ X Y,hm X Y]
  rw [Chart.complexHessian,Chart.type11,heq,heq,ht]
  ring


variable [FiniteDimensional ℝ E]

/-- Local ∂∂̄ lemma for a smooth closed real form of type (1,1) on a ball. -/
theorem potential_germ (hd : Module.finrank ℝ E = 2*n) (hj : ∀ V, j (j V) = -V)
    {W : Fin n → E} (hw : BT.SpansComplex j W) (hR : 0 < R)
    (hs : ∀ y ∈ ball p R, ContDiffAt ℝ ∞ β y)
    (ha : ∀ y ∈ ball p R, ∀ X Y, β y X Y = -β y Y X)
    (ht : ∀ y ∈ ball p R, ∀ X Y, β y (j X) (j Y) = β y X Y)
    (hc : ∀ y ∈ ball p R, ∀ X Y Z, fderiv ℝ β y X Y Z -
        fderiv ℝ β y Y X Z + fderiv ℝ β y Z X Y = 0) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ᶠ y in 𝓝 p,
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = β y X Y := by
  have hsol : SolvesDirection j n := solve_direction j
  let α := radial β p
  have hα (y) (hy : y ∈ ball p R) : ContDiffAt ℝ ∞ α y :=
    (radial_regular hs).contDiffAt (isOpen_ball.mem_nhds hy)
  obtain ⟨L,hL,hjL⟩ := coordinates hd hj hw
  let G := fun i => barPart j α (W i)
  have hg : ∀ᶠ x in 𝓝 p, (∀ i, ContDiffAt ℝ ∞ (G i) x) ∧
      ∀ i k, Dbar j (W i) (G k) x = Dbar j (W k) (G i) x := by
    filter_upwards [ball_mem_nhds p hR] with x hx
    exact ⟨fun i => bar_smooth (W i) (hα _ hx),fun i k =>
      compatible (hα _ hx) (radial_primitive hs ha hc hx) (ht _ hx) hj (W k) (W i)⟩
  obtain ⟨u,hu,he⟩ := solve_subset hsol W L hL hjL G hg Finset.univ
  have he' : ∀ᶠ z in 𝓝 p, Chart.dc (fun _ => j) (fun y => 2 * (u y).im) z =
      (2:ℝ) • (α z - fderiv ℝ (fun y => (u y).re) z) := by
    filter_upwards [he] with x hx
    exact recover_dc hj hw hu (fun i => hx i (Finset.mem_univ i))
  refine ⟨fun y => 2 * (u y).im,contDiff_const.mul (Complex.imCLM.contDiff.comp hu),?_⟩
  filter_upwards [ball_mem_nhds p hR,eventually_eventually_nhds.mpr he'] with x hx he''
  exact recover_potential hu (hα _ hx) he'' (radial_primitive hs ha hc hx) (ht _ hx)

section Manifold
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
    {J : EndField V M} {ωg : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)

/-- A holomorphic coordinate cover suffices. No choice of local potentials
or a right inverse for ∂̄ is part of the input. -/
theorem cover_of_holomorphic (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hcl : KahlerMass.Closed ωg)
    (hol : ∀ x : M, ∃ p : M, x ∈ (chartAt V p).source ∧
      ∃ j : V →L[ℝ] V, ∀ᶠ y in 𝓝 (extChartAt I₀ p x), inFrame J p y = j) :
    Nonempty (PotentialCover J ωg) := by
  apply cover_of_potentials
  intro x
  obtain ⟨q,hq,j,hj⟩ := hol x
  let p := extChartAt I₀ q x
  have hp : p ∈ (extChartAt I₀ q).target :=
    (extChartAt I₀ q).map_source (by simpa [mfld_simps] using hq)
  have hp' := extChartAt_target_mem_nhds' hp
  have haj : inFrame J q p = j := hj.self_of_nhds
  have hsq := frame_square hJ q hp
  obtain ⟨T,hT⟩ := exists_metric_frame _ hsq _ (form_skew hw q p)
    (form_type hw q hp) (inFrameForm_positive hw q hp)
  have ho := frameJ_orthogonal _ hsq _ (form_skew hw q p) T hT
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq _ hsq T) ho hd
  rw [haj] at he hsq
  have hfr := adapted_spans T e j he
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hp' hj)
  let A := inFrameForm ωg q
  have hβ (y) (hy : y ∈ ball p R) : ContDiffAt ℝ ∞ A y :=
    (hw.1 q).contDiffAt (extChartAt_target_mem_nhds' (hb hy).1)
  have ht (y) (hy : y ∈ ball p R) (X Y : V) : A y (j X) (j Y) = A y X Y := by
    have h : inFrame J q y = j := (hb hy).2
    rw [← h]
    exact form_type hw q (hb hy).1 X Y
  obtain ⟨ψ,hψ,hpot⟩ := potential_germ hd hsq hfr hR hβ (fun y _ => form_skew hw q y) ht
    (fun _ hy => coordinate_closed hw hcl q (hb hy).1)
  refine ⟨q,hq,j,ψ,?_⟩
  filter_upwards [hj,hpot] with y hy hpot'
  exact ⟨hy,hψ.contDiffAt,hpot'⟩
end Manifold
end MAKH.LocalPotential
