module
public import DiniEndpoint.ABLiftPatch

/-! Comparison of the horizontal and vertical second derivatives in a common chart. -/
@[expose] public section
noncomputable section
open Filter Topology Metric Set ContinuousLinearMap
open scoped ContDiff
namespace MAKH.AB.Lift
open OrbitCenter Profile
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ K : ℝ} {G : V × V → V} {b : V → V →L[ℝ] V →L[ℝ] V}
local notation "B" => V →L[ℝ] V →L[ℝ] V
local notation "Z" => V × V

variable {z X Y : V} {C R : ℝ} {u : V → ℝ} {q : V →L[ℝ] ℝ}

def row (G : V × V → V) (b : V → V →L[ℝ] V →L[ℝ] V) (u : V → ℝ) (z X Y : V) : ℝ :=
  (Jet.d2 (u ∘ G) (0,z) (dir G z X) (dir G z X) +
   Jet.d2 (u ∘ G) (0,z) (dir G z Y) (dir G z Y) +
   fderiv ℝ (u ∘ G) (0,z) (dir G z (b 0 X X)))/2

def face (G : V × V → V) (b : V → V →L[ℝ] V →L[ℝ] V) (u : V → ℝ) (z X Y : V) : ℝ :=
  (Jet.d2 (u ∘ G) (z,0) (0,X) (0,X) +
   Jet.d2 (u ∘ G) (z,0) (0,Y) (0,Y) +
   fderiv ℝ (u ∘ G) (z,0) (0,b z X X))/2

def correction (G : V × V → V) (b : V → V →L[ℝ] V →L[ℝ] V)
    (q : V →L[ℝ] ℝ) (z X Y : V) : ℝ :=
  (q (fderiv ℝ (accel G) 0 z X X) + q (fderiv ℝ (accel G) 0 z Y Y) +
    q (fderiv ℝ (drift G b) 0 z X X))/2

theorem correction_linear (G : V × V → V) (b : V → V →L[ℝ] V →L[ℝ] V)
    (q : V →L[ℝ] ℝ) (z X Y : V) (t : ℝ) :
    correction G b q (t • z) X Y = t*correction G b q z X Y := by
  simp only [correction,map_smul,smul_apply,smul_eq_mul]
  ring

theorem bound_pair {A : V →L[ℝ] V →L[ℝ] V} (hX : ‖X‖ = 1) :
    ‖A X X‖ ≤ ‖A‖ := by
  simpa [hX] using ((A X).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm X) (norm_nonneg _))

theorem lin_cost {F : V → V →L[ℝ] V →L[ℝ] V} (hf : Control F ρ C) (h₀ : F 0 = 0)
    (hz : ‖z‖ < ρ) (hX : ‖X‖ = 1) (hq : ‖q‖ ≤ R) (hd : ‖fderiv ℝ u z - q‖ ≤ R*‖z‖) :
    |fderiv ℝ u z (F z X X) - q (fderiv ℝ F 0 z X X)| ≤ 2*R*C*‖z‖^2 := by
  have ha := hf.lip z hz
  have hb := hf.taylor z hz
  rw [h₀,sub_zero] at ha hb
  have hR := (norm_nonneg _).trans hq
  have hi := ((fderiv ℝ u z - q).le_opNorm (F z X X)).trans
    (mul_le_mul hd ((bound_pair hX).trans ha) (norm_nonneg _) (by positivity))
  have hj := (q.le_opNorm ((F z - fderiv ℝ F 0 z) X X)).trans
    (mul_le_mul hq ((bound_pair hX).trans hb) (norm_nonneg _) hR)
  simp only [sub_apply,map_sub,Real.norm_eq_abs] at hi hj
  linarith only [abs_sub_le (fderiv ℝ u z (F z X X)) (q (F z X X)) (q (fderiv ℝ F 0 z X X)),hi,hj]

theorem quad_cost (hC : 0 < C) (hc : Controlled G b ρ C)
    (hz : ‖z‖ < ρ) (hX : ‖X‖ = 1) (hH : ‖Jet.d2 u z‖ ≤ R) :
    |Jet.d2 u z (left G z X) (left G z X) - Jet.d2 u z (right G z X) (right G z X)| ≤
      2*R*C^2*‖z‖^2 := by
  let A := Jet.d2 u z
  let L := left G z X
  let D := right G z X
  have hR := (norm_nonneg (Jet.d2 u z)).trans hH
  have hl : ‖L‖ ≤ C := ((left G z).le_opNorm X).trans (by simpa [hX] using hc.first.bound z hz)
  have hd : ‖D‖ ≤ C := ((right G z).le_opNorm X).trans (by simpa [hX] using hc.second.bound z hz)
  have he : ‖L-D‖ ≤ C*‖z‖^2 := by
    have hg := hc.velocity.taylor z hz
    have hr := (norm_nonneg _).trans_lt hz
    rw [(vanish hc.regular hr b).1,gap_slope hc.regular hr,zero_apply,sub_zero,sub_zero] at hg
    exact ((gap G z).le_opNorm X).trans (by simpa [hX] using hg)
  have bound (a d : V) : |A a d| ≤ R*‖a‖*‖d‖ := by
    rw [← Real.norm_eq_abs]
    exact ((A a).le_opNorm d).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm a).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))) (norm_nonneg _))
  change |A L L - A D D| ≤ _
  rw [show A L L - A D D = A (L-D) L + A D (L-D) by rw [map_sub,sub_apply,map_sub]; ring]
  calc
    _ ≤ R*‖L-D‖*‖L‖ + R*‖D‖*‖L-D‖ :=
      (abs_add_le _ _).trans (add_le_add (bound _ _) (bound _ _))
    _ ≤ R*(C*‖z‖^2)*C + R*C*(C*‖z‖^2) := by gcongr
    _ = _ := by ring

theorem row_cost (hC : 0 < C) (hc : Controlled G b ρ C) (hu : ContDiff ℝ ∞ u)
    (hz : ‖z‖ < ρ) (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hq : ‖q‖ ≤ R) (hd : ‖fderiv ℝ u z - q‖ ≤ R*‖z‖) (hH : ‖Jet.d2 u z‖ ≤ R) :
    |row G b u z X Y - face G b u z X Y - correction G b q z X Y| ≤
      (3*C+2*C^2)*R*‖z‖^2 := by
  have h₁ := hc.regular.2 (0,z) (by simpa using hz)
  have h₂ := hc.regular.2 (z,0) (by simpa using hz)
  have ha := hc.regular.1 z hz
  obtain ⟨_,he,hb⟩ := vanish hc.regular ((norm_nonneg _).trans_lt hz) b
  have hx := abs_le.mp (lin_cost hc.acceleration he hz hX hq hd)
  have hy := abs_le.mp (lin_cost hc.acceleration he hz hY hq hd)
  have hw := abs_le.mp (lin_cost hc.drift hb hz hX hq hd)
  have hxx := abs_le.mp (quad_cost hC hc hz hX hH)
  have hyy := abs_le.mp (quad_cost hC hc hz hY hH)
  unfold row face correction
  simp only [mixed_chain h₁.1 hu,mixed_chain h₂.1 hu,fderiv_comp _
    (hu.differentiable (by simp) _) (h₁.1.differentiableAt (by simp)),
    fderiv_comp _ (hu.differentiable (by simp) _) (h₂.1.differentiableAt (by simp)),
    ha.1,ha.2,comp_apply]
  simp only [accel,drift,sub_apply,bilinearComp_apply,comp_apply,compL_apply,
    left,right,inr_apply,map_sub] at hx hy hw hxx hyy
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hw.1,hw.2,hxx.1,hxx.2,hyy.1,hyy.2]

end MAKH.AB.Lift
