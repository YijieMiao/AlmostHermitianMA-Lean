module

public import MAKH.CTWDirection
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! CTW (2.4): identify the derivative definition with the wedge formula. -/

noncomputable section

open Bundle Module Filter Set Topology ExteriorAlgebra
open scoped Manifold ContDiff

namespace MAKH.CTW

open Intrinsic Strong Chart AH

private theorem power_first_variation {B : Type*} [Ring B] [Algebra ℝ B]
    {a b : B} (hab : Commute a b) (n : ℕ) (L : B →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => L ((a + t • b) ^ n))
      ((n : ℝ) * L (a ^ (n-1) * b)) 0 := by
  induction n generalizing L with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const _ _
  | succ n ih =>
    let U := L.comp (LinearMap.mulRight ℝ a)
    let W := L.comp (LinearMap.mulRight ℝ b)
    have h := (ih U).add ((hasDerivAt_id' (0:ℝ)).mul (ih W))
    have hf : (fun t : ℝ => L ((a + t • b) ^ (n+1))) =
        (fun t : ℝ => U ((a + t • b) ^ n)) +
        ((fun t : ℝ => t) * (fun t : ℝ => W ((a+t • b) ^ n))) := by
      ext t
      rw [pow_succ,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
      rfl
    rw [hf]
    simp only [zero_smul,add_zero,one_mul,zero_mul,Nat.add_sub_cancel] at h ⊢
    cases n with
    | zero => simpa [U,W] using h
    | succ n =>
      have he : U (a ^ (n+1-1) * b) = W (a ^ (n+1)) := by
        change L (a ^ (n+1-1) * b * a) = L (a ^ (n+1) * b)
        rw [Nat.add_sub_cancel,mul_assoc,hab.symm.eq,← mul_assoc,pow_succ]
      rw [he] at h
      rw [Nat.cast_succ,add_mul,one_mul]
      exact h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Two-forms commute in the exterior algebra, even when degenerate. -/
theorem realWedge_commute (A H : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (hh : ∀ X Y, H X Y = -H Y X) :
    Commute (realWedge A ha) (realWedge H hh) := by
  have h (x y z : Module.Dual ℝ E) : Commute (ι ℝ x * ι ℝ y) (ι ℝ z) := by
    have swap (v w : Module.Dual ℝ E) : ι ℝ v * ι ℝ w = -(ι ℝ w * ι ℝ v) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w)
    show _ * _ = _ * _
    rw [mul_assoc,swap y z,mul_neg,← mul_assoc,swap x z,neg_mul,neg_neg,mul_assoc]
  let e := Module.finBasis ℝ E
  rw [realWedge_expansion e A,realWedge_expansion e H]
  apply Commute.sum_left
  intro _ _
  apply Commute.sum_left
  intro _ _
  apply Commute.sum_right
  intro _ _
  apply Commute.sum_right
  intro _ _
  exact (((h _ _ _).mul_right (h _ _ _)).smul_left _).smul_right _

theorem realWedge_line (A H : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (hh : ∀ X Y, H X Y = -H Y X) (t : ℝ) :
    realWedge (A + t • H) (line_skew ha hh t) =
      realWedge A ha + t • realWedge H hh := by
  unfold realWedge
  apply (asRealWedge_eq_iff _ _ (Submodule.add_mem _ (asRealWedge_mem _ ha)
    (Submodule.smul_mem _ _ (asRealWedge_mem _ hh)))).mpr
  intro X Y
  rw [map_add,map_smul]
  exact congrArg₂ (· + ·) (asRealWedge_eval A.toLinearMap₁₂ ha X Y)
    (congrArg (t • ·) (asRealWedge_eval H.toLinearMap₁₂ hh X Y))

private theorem derivative_wedge (A H : Tensor E)
    (ha : ∀ X Y, A X Y = -A Y X) (hh : ∀ X Y, H X Y = -H Y X)
    {v : ℝ → ℝ} {r : ℝ}
    (he : ∀ᶠ t : ℝ in 𝓝 0, realWedge (A+t • H) (line_skew ha hh t) ^ n =
      v t • realWedge A ha ^ n)
    (hv : HasDerivAt v r 0) :
    (n : ℝ) • (realWedge A ha ^ (n-1) * realWedge H hh) = r • realWedge A ha ^ n := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero]
  have hp := power_first_variation (realWedge_commute A H ha hh) n L
  have h : (fun t : ℝ => L ((realWedge A ha + t • realWedge H hh) ^ n)) =ᶠ[𝓝 0]
      (fun t => v t * L (realWedge A ha ^ n)) := by
    filter_upwards [he] with t ht
    rw [← realWedge_line,ht,map_smul,smul_eq_mul]
  exact hp.unique ((hv.mul_const _).congr_of_eventuallyEq h)

/-- In the trace convention of Theorem 1.3 the reference form need not
be the additive background form of the equation. -/
theorem LogVariation.to_wedge {A H : Tensor E}
    {ha : ∀ X Y, A X Y = -A Y X} {hh : ∀ X Y, H X Y = -H Y X}
    {r : ℝ} (hr : LogVariation n A H ha hh r) (hne : realWedge A ha ^ n ≠ 0) :
    (n : ℝ) • (realWedge A ha ^ (n-1) * realWedge H hh) = r • realWedge A ha ^ n := by
  obtain ⟨q,hq,he⟩ := hr
  have h0 : Real.exp (q 0) = 1 := by
    apply smul_left_injective ℝ hne
    have hz := he.self_of_nhds
    rw [realWedge_line A H ha hh 0,zero_smul,add_zero] at hz
    exact hz.symm.trans (one_smul ℝ _).symm
  have hv := hq.exp
  rw [h0,one_mul] at hv
  exact derivative_wedge A H ha hh he hv

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f : M → ℝ}

/-- CTW (2.4), without scalar division. Both sides are actual exterior powers. -/
theorem canonical_iff_wedge (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) :
    Canonical n hw η f ↔ ∀ p : M,
      (n : ℝ) • (realWedge (atCenter ωg p) (center_skew hw p) ^ (n-1) *
        realWedge (direction (inFrame J p) (localPotential E η p) (chartAt E p p))
          (direction_skew _ _ _)) =
      f p • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  obtain ⟨g,hg⟩ := (exists_unique_canonical hd hJ hw η).exists
  obtain ⟨V,hv⟩ := (exists_unique_volumePath hd hJ hw η).exists
  have h (p : M) := derivative_wedge (n := n) (atCenter ωg p)
    (direction (inFrame J p) (localPotential E η p) (chartAt E p p))
    (center_skew hw p) (direction_skew _ _ _) (Eventually.of_forall fun t => hv t p)
    (volumePath_deriv hd hJ hv hg p)
  constructor
  · intro hf
    rw [(exists_unique_canonical hd hJ hw η).unique hf hg]
    exact h
  intro he
  have hfg : f = g := by
    ext p
    have hne := realWedge_power_ne_zero hd _ (frame_square hJ p (mem_extChartAt_target p))
      _ (center_skew hw p) (center_type hw p) (center_positive hw p)
    exact smul_left_injective ℝ hne ((he p).symm.trans (h p))
  rwa [hfg]

end MAKH.CTW
