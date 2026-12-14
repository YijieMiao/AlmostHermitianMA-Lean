module

public import MAKH.DifferenceCoefficientsBasic

@[expose] public section
noncomputable section
open Metric Set Matrix Filter Topology TauCeti.PDE
open scoped NNReal ContDiff RealInnerProductSpace
namespace MAKH.Boot

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {m : ℕ}
local notation "ι" => Fin (m + 1)
local notation "X" => EuclideanSpace ℝ (Fin (m + 1))
local notation "b" => EuclideanSpace.basisFun (Fin (m + 1)) ℝ

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


/-- A notation fixing the normed-space instance used by the linearization. -/
abbrev CoeffDual (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ

theorem coeff_Holder {α K : ℝ≥0} {a : X → CoeffDual (Data X Z)} {S : Set X}
    (ha : HolderOnWith K α a S) (i j : ι) :
    HolderOnWith K α (fun x => coeff (a x) i j) S := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hd := ha.dist_le hx hy
  rw [dist_eq_norm] at hd
  rw [dist_eq_norm]
  have h := (a x - a y).le_opNorm (tensorEntry Z (b i) (b j))
  rw [tensor_norm,(b).norm_eq_one,(b).norm_eq_one,one_mul,mul_one] at h
  exact h.trans hd

theorem tensor_scale (v : X) (a : ℝ) :
    tensorEntry Z (a • v) (a • v) = a^2 • tensorEntry Z v v := by
  simp only [tensorEntry,Prod.smul_mk,smul_zero]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext x y
  simp only [ContinuousLinearMap.smulRight_apply,smul_apply,
    innerSL_apply_apply,real_inner_smul_left,smul_eq_mul]
  ring

/-- Strict positivity on rank-one increments is quantitative by compactness
of the unit sphere, without a symmetry hypothesis on the linearization. -/
theorem rank_coercive (A : CoeffDual (Data X Z))
    (ha : ∀ v : X, v ≠ 0 → 0 < A (tensorEntry Z v v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : X, c * ‖v‖^2 ≤ A (tensorEntry Z v v) := by
  let f (v : X) := A (tensorEntry Z v v)
  have hcont : Continuous f := by
    unfold f
    simp_rw [← coeff_dot,dotProduct,mulVec,dotProduct]
    fun_prop
  have hs : (sphere (0:X) 1).Nonempty := ⟨b 0,by simp⟩
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:X) 1).exists_isMinOn hs hcont.continuousOn
  refine ⟨f u,ha u (by rintro rfl; simp at hu),?_⟩
  intro v
  by_cases hv : v = 0
  · have hz := congrArg A (tensor_scale (Z:=Z) v 0)
    simp only [zero_smul,map_smul,smul_eq_mul,zero_pow (show 2 ≠ 0 by decide),zero_mul] at hz
    rw [hv,hz]
    simp
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ sphere (0:X) 1 := by simp [w,norm_smul,norm_ne_zero_iff.mpr hv]
  have he : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have ht := tensor_scale (Z:=Z) w ‖v‖
  rw [he] at ht
  rw [ht,map_smul,smul_eq_mul,mul_comm (f u)]
  exact mul_le_mul_of_nonneg_left (hm hw) (sq_nonneg _)

theorem coeff_elliptic {F : Data X Z → ℝ} {q : Data X Z} (hel : Elliptic F q) :
    ∃ l L : ℝ, ∃ W ∈ 𝓝 (D F q),
      ∀ (a : X → CoeffDual (Data X Z)) (S : Set X), (∀ x ∈ S, a x ∈ W) →
      UniformlyEllipticOn S (fun x => coeff (a x)) l L := by
  let A := D F q
  obtain ⟨c,hc,hbound⟩ := rank_coercive A hel
  refine ⟨c/2,‖A‖ + c/2,ball A (c/2),ball_mem_nhds _ (half_pos hc),?_⟩
  intro a S ha
  rw [uniformlyEllipticOn_iff]
  refine ⟨half_pos hc,le_add_of_nonneg_left (norm_nonneg _),?_⟩
  intro x hx
  have hd := (mem_ball.mp (ha x hx)).le
  rw [dist_eq_norm] at hd
  constructor
  · intro v
    rw [Matrix.toQuadraticForm'_apply,coeff_dot]
    have hh := (a x - A).le_opNorm (tensorEntry Z v v)
    rw [tensor_norm,← sq,sub_apply,Real.norm_eq_abs] at hh
    have hdiff := (neg_le_abs _).trans
      (hh.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v‖)))
    linarith only [hbound v,hdiff]
  intro v w
  rw [coeff_dot,← Real.norm_eq_abs]
  have hu : ‖a x‖ ≤ ‖A‖ + c/2 := by linarith only [norm_le_norm_sub_add (a x) A,hd]
  refine ((a x).le_opNorm _).trans ?_
  rw [tensor_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end MAKH.Boot
