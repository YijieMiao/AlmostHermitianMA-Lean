module

public import MAKH.SectionTwoVolume
public import MAKH.AlmostRatio

@[expose] public section
noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000

open MAKH.TwoPoint _root_.Riemannian.Tensor
open scoped ENNReal

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The unmodified background Riemannian metric realizes the density
of the given top power divided by n factorial. -/
theorem background_density (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (a x : M) :
    exteriorDensity hd hw a x = chartVolumeDensity (I:=I₀) a x := by
  let σ : Fin (n+n) ≃ Fin (finrank ℝ E) := finCongr ((two_mul n).symm.trans hd.symm)
  let v := fun i => chartLocalFrame (I:=I₀) a (σ i) x
  have h' := wedge_density (E:=E) hd (J x) (hj.2 x)
    (ωg x) (hw.2.1 x) (hw.2.2.1 x) (hw.2.2.2 x) v
  refine h'.trans ?_
  rw [chartVolumeDensity_def,← Matrix.det_submatrix_equiv_self σ]
  refine congrArg (fun A => Real.sqrt (Matrix.det A)) (Matrix.ext fun i j => ?_)
  rw [Matrix.of_apply, Matrix.submatrix_apply, chartGramMatrix_apply]
  exact hg x _ _

/-- The measure ω_gⁿ. -/
def topVolume (n : ℕ) : Measure M := (n.factorial : ℝ≥0∞) • dV

/-- The manuscript volume V_g. -/
def totalVolume (n : ℕ) : ℝ := (topVolume (E:=E) (M:=M) n).real univ

/-- Normalization of ω_gⁿ by its total mass. -/
def volumeLaw (n : ℕ) : Measure M :=
  ((topVolume (E:=E) (M:=M) n) univ)⁻¹ • topVolume (E:=E) n

local notation "ν" => topVolume (E:=E) (M:=M) n

theorem topVolume_finite : IsFiniteMeasure ν := by
  constructor
  rw [topVolume,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)

theorem totalVolume_eq :
    totalVolume (E:=E) (M:=M) n = n.factorial * (dV).real univ := by
  simp only [totalVolume,Measure.real,topVolume,smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_natCast]

theorem totalVolume_pos [Nonempty M] : 0 < totalVolume (E:=E) (M:=M) n := by
  rw [totalVolume_eq]
  have hv : 0 < (dV).real univ := ENNReal.toReal_pos
    (isOpen_univ.measure_pos dV univ_nonempty).ne' (measure_lt_top _ _).ne
  exact mul_pos (by exact_mod_cast Nat.factorial_pos n) hv

theorem volumeLaw_probability [Nonempty M] :
    IsProbabilityMeasure (volumeLaw (E:=E) (M:=M) n) := by
  have : IsFiniteMeasure ν := topVolume_finite
  have hn : ν univ ≠ 0 := by
    intro hz
    have hh := totalVolume_pos (E:=E) (M:=M) (n:=n)
    simp [totalVolume,Measure.real,hz] at hh
  constructor
  rw [volumeLaw,smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hn (measure_lt_top _ _).ne]

theorem volumeLaw_integral (f : M → ℝ) :
    (∫ x, f x ∂volumeLaw (E:=E) n) =
      (totalVolume (E:=E) (M:=M) n)⁻¹ * (∫ x, f x ∂ν) := by
  rw [volumeLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rfl

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The coordinate integral for the full exterior power, with the
factorial cancelled against the Riemannian volume density. -/
theorem topVolume_chart (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {a : M} {s : Set M} (hs : s ⊆ (chartAt E a).source)
    (hs' : MeasurableSet s) (f : M → ℝ) :
    let σ : Fin (n+n) ≃ Fin (finrank ℝ E) := finCongr ((two_mul n).symm.trans hd.symm)
    (∫ x in s, f x ∂ν) =
      ∫ y in (extChartAt I₀ a) '' s,
        let x := (extChartAt I₀ a).symm y
        |wedgeEval (fun i => chartLocalFrame (I:=I₀) a (σ i) x)
          (realWedge (ωg x) (hw.2.1 x) ^ n)| * f x ∂(finBasis ℝ E).addHaar := by
  intro σ
  rw [topVolume,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_natCast,
    smul_eq_mul,setIntegral_riemannianVolume_of_subset (I:=I₀) hs hs' f,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul,← background_density hd hj hw hg,exteriorDensity]
  have hne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  dsimp only [σ]
  field_simp

end MAKH.Abp
