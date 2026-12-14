module
public import MAKH.ViscAlex
public import MAKH.FrozenChainField
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron

variable {d : Type*} [Fintype d] [DecidableEq d] {l L : ℝ}

def slopes (d : Type*) [DecidableEq d] (l L : ℝ) : Set (Matrix d d ℝ) :=
  Icc (l • (1 : Matrix d d ℝ)) (L • (1 : Matrix d d ℝ))

def upper (l L : ℝ) (H : Matrix d d ℝ) :=
  sSup ((fun A => (A * H).trace) '' slopes d l L)

theorem compact_slopes (hl : 0 < l) (hL : l ≤ L) : IsCompact (slopes d l L) := by
  let b : d → d → ℝ := fun _ _ => L
  have hc : Continuous (fun v : d → d → ℝ => Matrix.of v) := by fun_prop
  refine (isCompact_Icc (a:=-b) (b:=b) |>.image hc).of_isClosed_subset isClosed_Icc ?_
  intro A hA
  have h (i j : d) : |A i j| ≤ L := by
    have he := (sandwich_bilinear hl hL hA.1 hA.2).2
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [dotProduct,Matrix.mulVec,PiLp.single_apply] using he
  exact ⟨fun i j => A i j,⟨fun i j => (abs_le.mp (h i j)).1,
    fun i j => (abs_le.mp (h i j)).2⟩,rfl⟩

theorem upper_continuous (hl : 0 < l) (hL : l ≤ L) :
    Continuous (upper (d:=d) l L) := by
  refine (compact_slopes (d:=d) hl hL).continuous_sSup
    (f:=fun H A => (A * H).trace) ?_
  change Continuous (fun p : Matrix d d ℝ × Matrix d d ℝ => (p.2 * p.1).trace)
  fun_prop

theorem slope_mem (d : Type*) [Fintype d] [DecidableEq d] (hL : l ≤ L) :
    l • (1 : Matrix d d ℝ) ∈ slopes d l L := by
  refine ⟨le_rfl,Matrix.le_iff.mpr ?_⟩
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hL)

theorem upper_ge (hl : 0 < l) (hL : l ≤ L)
    {A : Matrix d d ℝ} (ha : A ∈ slopes d l L) (H : Matrix d d ℝ) :
    (A * H).trace ≤ upper l L H := by
  have hc : Continuous (fun B : Matrix d d ℝ => (B * H).trace) := by fun_prop
  exact le_csSup ((compact_slopes hl hL).image hc).bddAbove ⟨A,ha,rfl⟩

theorem upper_eq (hl : 0 < l) (hL : l ≤ L) (H : Matrix d d ℝ) :
    ∃ A ∈ slopes d l L, upper l L H = (A * H).trace := by
  have hc : Continuous (fun B : Matrix d d ℝ => (B * H).trace) := by fun_prop
  obtain ⟨A,ha,he⟩ := (compact_slopes (d:=d) hl hL).exists_isMaxOn
    ⟨_,slope_mem d hL⟩ hc.continuousOn
  refine ⟨A,ha,le_antisymm (csSup_le ⟨_,A,ha,rfl⟩ ?_) (upper_ge hl hL ha _)⟩
  rintro _ ⟨B,hb,rfl⟩
  exact he hb

end MAKH.Regularize
