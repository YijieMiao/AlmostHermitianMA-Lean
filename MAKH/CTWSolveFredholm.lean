module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section

open Filter Topology
namespace MAKH.CTW

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- An injective compact perturbation of an isomorphism onto the target is onto. -/
theorem compact_correction (N P : X →L[ℝ] Y) (hp : IsCompactOperator P)
    (hs : Function.Bijective (N-P : X →L[ℝ] Y)) (h0 : ∀ x, N x = 0 → x = 0) :
    ∃ V : X ≃L[ℝ] Y, ∀ x, V x = N x := by
  let U := ContinuousLinearEquiv.ofBijective (N-P)
    (LinearMap.ker_eq_bot.mpr hs.1) (LinearMap.range_eq_top.mpr hs.2)
  let K : Y →L[ℝ] Y := -(P.comp U.symm.toContinuousLinearMap)
  have hk : IsCompactOperator K := (hp.comp_clm U.symm.toContinuousLinearMap).neg
  have he (y : Y) : (1-K : Y →L[ℝ] Y) y = N (U.symm y) := by
    have h : N (U.symm y) - P (U.symm y) = y := U.apply_symm_apply y
    change y - -P (U.symm y) = _
    rw [sub_neg_eq_add]; exact (eq_add_of_sub_eq h).symm
  have hsur : Function.Surjective N := by
    rcases hk.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with H|H
    · obtain ⟨y,hy⟩ := H.exists_hasEigenvector
      have hei : K y = y := by simpa using hy.apply_eq_smul
      have hy' : N (U.symm y) = 0 := by rw [← he]; change y - K y = 0; rw [hei, sub_self]
      exact (hy.2 (U.symm.injective ((h0 _ hy').trans (map_zero U.symm).symm))).elim
    rw [spectrum.mem_resolventSet_iff, map_one,
      ContinuousLinearMap.isUnit_iff_bijective] at H
    intro f
    obtain ⟨y,hy⟩ := H.2 f
    exact ⟨U.symm y, (he y).symm.trans hy⟩
  have hinj : Function.Injective N := by
    intro x z h
    exact sub_eq_zero.mp (h0 _ (by rw [map_sub,h,sub_self]))
  exact ⟨ContinuousLinearEquiv.ofBijective N
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsur), fun _ => rfl⟩

end MAKH.CTW
