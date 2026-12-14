module

public import MAKH.BTMatrix
public import MAKH.BTDet
public import MAKH.BTParametric
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {n : ℕ}
local notation "Mₙ" => Matrix (Fin n) (Fin n) ℂ

/-- The determinant differential is jointly continuous, including at
singular matrices. -/
theorem lin_joint : Continuous (fun p : Mₙ × Mₙ => lin p.1 p.2) := by
  unfold lin
  apply continuous_finsetSum
  intro i _
  exact (continuous_fst.matrix_updateRow i
    (continuous_pi (fun j => continuous_snd.matrix_elem i j))).matrix_det

/-- The affine segment is differentiated at arbitrary real parameters.
No matrix inverse enters the calculation. -/
theorem det_path_deriv (A B : Mₙ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (A + s • B).det.re) (lin (A + t • B) B).re t := by
  have hh := (hasDerivAt_det_line (A+t • B) B).scomp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have h (s : ℝ) : A + t • B + (s-t) • B = A + s • B := by
    rw [add_assoc,← add_smul,show t + (s-t) = s by ring]
  simp only [Function.comp_def,one_smul,h] at hh
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u q ρ : E → ℝ} {K : Set E}

set_option maxHeartbeats 400000 in
theorem matrix_weighted_deriv {U : ℝ → E → Mₙ} {A B : E → Mₙ}
    (hK : IsCompact K) (hA : ContinuousOn A K) (hB : ContinuousOn B K)
    (he : ∀ s x, x ∈ K → U s x = A x + s • B x) (hρ : ContinuousOn ρ K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in K, ρ x * (U s x).det.re)
      (∫ x in K, ρ x * (lin (U t x) (B x)).re) t := by
  have hU : ContinuousOn (fun p : ℝ × E => U p.1 p.2) (univ ×ˢ K) := by
    have h₁ := hA.comp (continuousOn_snd (s:= (univ: Set ℝ) ×ˢ K)) (fun _ h => h.2)
    have h₂ := hB.comp (continuousOn_snd (s:= (univ: Set ℝ) ×ˢ K)) (fun _ h => h.2)
    exact (h₁.add (continuousOn_fst.smul h₂)).congr (fun p h => he p.1 p.2 h.2)
  refine compact_deriv (μ:=volume) hK (g:=fun s x => ρ x * (lin (U s x) (B x)).re)
    (f:=fun s x => ρ x * (U s x).det.re) ?_ ?_ ?_ t
  · intro s
    have hs : ContinuousOn (U s) K :=
      (hA.add (hB.const_smul s)).congr (he s)
    have hdet : Continuous (fun A : Mₙ => A.det.re) :=
      Complex.continuous_re.comp continuous_id.matrix_det
    exact hρ.mul (hdet.comp_continuousOn hs)
  · have h₁ := hρ.comp (continuousOn_snd (s:= (univ: Set ℝ) ×ˢ K)) (fun _ h => h.2)
    have h₂ := hB.comp (continuousOn_snd (s:= (univ: Set ℝ) ×ˢ K)) (fun _ h => h.2)
    have h₃ : Continuous (fun v : Mₙ × Mₙ => (lin v.1 v.2).re) :=
      Complex.continuous_re.comp (lin_joint (n:=n))
    have h₄ := h₃.comp_continuousOn (hU.prodMk h₂)
    exact h₁.mul h₄
  · intro x hx s
    simp only [he _ x hx]
    exact (det_path_deriv (A x) (B x) s).const_mul (ρ x)

set_option maxHeartbeats 440000 in
/-- Differentiate the weighted mass over an arbitrary compact domain.
All domination and integrability assertions follow from the two C²
potentials and the continuity of the fixed weight. -/
theorem weighted_deriv (J : E →L[ℝ] E) (v : Fin n → E) (hK : IsCompact K)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x) (hq : ∀ x ∈ K, ContDiffAt ℝ 2 q x)
    (hρ : ContinuousOn ρ K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in K,
      ρ x * density J v (fun y => q y + s * (u y - q y)) x)
      (∫ x in K, ρ x * (lin (matrix J v (fun y => q y + t * (u y - q y)) x)
        (matrix J v u x - matrix J v q x)).re) t := by
  exact matrix_weighted_deriv (U:=fun s => matrix J v (fun y => q y + s * (u y - q y)))
    hK (matrix_continuousOn J v hq)
    ((matrix_continuousOn J v hu).sub (matrix_continuousOn J v hq))
    (fun s x hx => matrix_path J v (hu x hx) (hq x hx) s) hρ t

end MAKH.BT
