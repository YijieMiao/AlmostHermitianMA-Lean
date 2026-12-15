module

public import DiniEndpoint.ABRescaleLog

/-!
# Estimates on the compact cylinder of rescaled coordinates
-/
@[expose] public section
noncomputable section
open Set Filter Metric Topology Matrix
open scoped Matrix.Norms.L2Operator ContDiff
namespace MAKH.ABSharp
set_option maxHeartbeats 1500000

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] {C D : ℝ}

structure UnitEst (f : E → V) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  size : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ C
  lip : ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ‖f x - f y‖ ≤ C * ‖x-y‖

namespace UnitEst
variable {f g : E → V}
theorem mono (h : UnitEst f C) (he : C ≤ D) : UnitEst f D :=
  ⟨h.nonneg.trans he,fun x hx => (h.size x hx).trans he,fun x hx y hy =>
    (h.lip x hx y hy).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

theorem add (h : UnitEst f C) (h' : UnitEst g D) :
    UnitEst (fun x => f x + g x) (C+D) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,fun x hx => (norm_add_le _ _).trans
    (add_le_add (h.size x hx) (h'.size x hx)),?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.lip x hx y hy) (h'.lip x hx y hy))

theorem sub (h : UnitEst f C) (h' : UnitEst g D) :
    UnitEst (fun x => f x - g x) (C+D) := by
  refine ⟨add_nonneg h.nonneg h'.nonneg,fun x hx => (norm_sub_le _ _).trans
    (add_le_add (h.size x hx) (h'.size x hx)),?_⟩
  intro x hx y hy
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.lip x hx y hy) (h'.lip x hx y hy))

theorem smul [NormedSpace ℝ V] (h : UnitEst f C) (a : ℝ) :
    UnitEst (fun x => a • f x) (|a| *C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,?_,?_⟩
  · intro x hx
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.size x hx) (abs_nonneg _)
  · intro x hx y hy
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip x hx y hy) (abs_nonneg _)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

theorem mulLeft {f : E → Mat} (h : UnitEst f C) (A : Mat) :
    UnitEst (fun x => A * f x) (‖A‖*C) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nonneg,?_,?_⟩
  · intro x hx
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.size x hx) (norm_nonneg _))
  · intro x hx y hy
    rw [← mul_sub,mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.lip x hx y hy) (norm_nonneg _))

theorem mulRight {f : E → Mat} (h : UnitEst f C) (A : Mat) :
    UnitEst (fun x => f x * A) (C*‖A‖) := by
  refine ⟨mul_nonneg h.nonneg (norm_nonneg _),?_,?_⟩
  · intro x hx
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h.size x hx) (norm_nonneg _))
  · intro x hx y hy
    rw [← sub_mul,mul_right_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h.lip x hx y hy) (norm_nonneg _))

end UnitEst

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ V]

theorem profile_bounds {f : ℝ × E → V} {R : ℝ} (hR : 0 < R)
    (hf : ∀ s ∈ Icc 0 R, ∀ y : E, ‖y‖ ≤ 1 → ContDiffAt ℝ ∞ f (s,y)) :
    ∃ C : ℝ, 1 ≤ C ∧ UnitEst (fun x => f (0,x)) C ∧
      ∀ s ∈ Icc 0 R, UnitEst (fun x => f (s,x) - f (0,x)) (C*s) := by
  let S := Icc (0:ℝ) R ×ˢ closedBall (0:E) 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : Convex ℝ S := (convex_Icc _ _).prod (convex_closedBall _ _)
  let D := fderiv ℝ f
  have hf' (z) (hz : z ∈ S) : ContDiffAt ℝ ∞ f z :=
    hf z.1 hz.1 z.2 (by simpa using hz.2)
  have hD (z) (hz : z ∈ S) : ContDiffAt ℝ ∞ D z := (hf' z hz).fderiv_right (by simp)
  have hDD (z) (hz : z ∈ S) : ContDiffAt ℝ ∞ (fderiv ℝ D) z :=
    (hD z hz).fderiv_right (by simp)
  obtain ⟨a,ha⟩ := hS.exists_bound_of_continuousOn (f:=f)
    (fun z hz => (hf' z hz).continuousAt.continuousWithinAt)
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn (f:=D)
    (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
  obtain ⟨c,hd⟩ := hS.exists_bound_of_continuousOn (f:=fderiv ℝ D)
    (fun z hz => (hDD z hz).continuousAt.continuousWithinAt)
  let C := max 1 (max a (max b c))
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h₀ (x : E) (hx : ‖x‖ ≤ 1) : ((0:ℝ),x) ∈ S :=
    ⟨⟨le_rfl,hR.le⟩,by simpa using hx⟩
  have lip (z) (hz : z ∈ S) (w) (hw : w ∈ S) :
      ‖f z - f w‖ ≤ C * ‖z-w‖ :=
    hc.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hf' x hx).differentiableAt (by simp))
      (fun x hx => (hb x hx).trans (show b ≤ C from le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) hw hz
  refine ⟨C,hC,⟨hC0,fun x hx => (ha _ (h₀ x hx)).trans
    (le_max_of_le_right (le_max_left _ _)),?_⟩,?_⟩
  · intro x hx y hy
    simpa [Prod.norm_def,Prod.mk_sub_mk] using lip _ (h₀ x hx) _ (h₀ y hy)
  intro s hs
  have hs' (x : E) (hx : ‖x‖ ≤ 1) : (s,x) ∈ S := ⟨hs,by simpa using hx⟩
  have hcs := mul_nonneg hC0 hs.1
  refine ⟨hcs,?_,?_⟩
  · intro x hx
    simpa [Prod.norm_def,Prod.mk_sub_mk,Real.norm_of_nonneg hs.1,hs.1] using
      lip _ (hs' x hx) _ (h₀ x hx)
  intro x hx y hy
  let I := ContinuousLinearMap.inr ℝ ℝ E
  have hder (u : ℝ) (z : E) (hz : (u,z) ∈ S) :
      HasFDerivAt (fun v => f (u,v)) ((D (u,z)).comp I) z := by
    exact ((hf' _ hz).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_const (𝕜:=ℝ) u z).prodMk (hasFDerivAt_id z))
  let g := fun z : E => f (s,z) - f (0,z)
  let A := fun z : E => (D (s,z) - D (0,z)).comp I
  have H (z) (hz : z ∈ closedBall (0:E) 1) : HasFDerivAt g (A z) z ∧ ‖A z‖ ≤ C*s := by
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    refine ⟨?_,ContinuousLinearMap.opNorm_le_bound _ hcs ?_⟩
    · exact (hder s z (hs' _ hz')).sub (hder 0 z (h₀ _ hz'))
    intro v
    have he : ‖D (s,z) - D (0,z)‖ ≤ C * ‖(s,z)-((0:ℝ),z)‖ :=
      hc.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hD w hw).differentiableAt (by simp))
        (fun w hw => (hd w hw).trans (show c ≤ C from le_max_of_le_right (le_max_of_le_right
          (le_max_right _ _)))) (h₀ z hz') (hs' z hz')
    have he' : ‖D (s,z) - D (0,z)‖ ≤ C*s := by
      simpa [Prod.norm_def,Prod.mk_sub_mk,Real.norm_of_nonneg hs.1,hs.1] using he
    have hi : ‖I v‖ = ‖v‖ := by simp [I,Prod.norm_def]
    exact ((D (s,z) - D (0,z)).le_of_opNorm_le he' (I v)).trans (by rw [hi])
  exact (convex_closedBall (0:E) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (H z hz).1.hasFDerivWithinAt) (fun z hz => (H z hz).2)
    (by simpa using hy) (by simpa using hx)

end MAKH.ABSharp
