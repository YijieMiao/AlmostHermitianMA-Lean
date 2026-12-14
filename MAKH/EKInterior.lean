module

public import MAKH.EKClassical

@[expose] public section

noncomputable section

open Matrix Set Metric MAKH.Perron
namespace MAKH.Frozen

universe w
variable {d : Type w} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ


/-- Actual Fréchet Hessian under translation followed by dilation. -/
theorem shifted_d2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V → ℝ) (z : V) (r : ℝ) (x : V) :
    Jet.d2 (fun y ↦ u (z + r • y)) x = r^2 • Jet.d2 u (z + r • x) := by
  let f := fun w ↦ u (z + w)
  have h₁ : fderiv ℝ (fun y ↦ f (r • y)) = r • (fun w ↦ fderiv ℝ f (r • w)) :=
    funext fun _ ↦ fderiv_comp_smul r
  have h₂ : fderiv ℝ f = fun w ↦ fderiv ℝ u (z+w) :=
    funext fun _ ↦ fderiv_comp_add_left z
  have hlin (g : V → V →L[ℝ] ℝ) :
      fderiv ℝ (r • g) = r • fderiv ℝ g := fderiv_const_smul_field (𝕜 := ℝ) (f := g) r
  change fderiv ℝ (fderiv ℝ (fun y ↦ f (r • y))) x = _
  rw [h₁,hlin,Pi.smul_apply,fderiv_comp_smul,smul_smul,← sq,h₂,fderiv_comp_add_left]
  rfl

variable {l L D ν : ℝ}

omit [Nonempty d] [DecidableEq d] in
/-- Apply the centre estimate after moving the centre and reducing the
radius to 1/2. The transformed operator has the same ellipticity window. -/
theorem ek_recenter (hek : EKOnUnit e l L D ν)
    {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G)
    {u : E → ℝ} (hb : ∀ y ∈ closedBall (0:E) 1, |u y| ≤ 1)
    (hu : ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0)
    (z : E) (hz : z ∈ ball (0:E) (1/2)) :
    ‖Jet.d2 u z‖ ≤ 4*D ∧
      ∀ y : E, ‖y-z‖ < 1/4 → ‖Jet.d2 u y - Jet.d2 u z‖ ≤ 4*D*(2:ℝ)^ν*‖y-z‖^ν := by
  let T := fun x : E ↦ z + (1/2:ℝ) • x
  let w := fun x ↦ u (T x)
  have hT : ContDiff ℝ 2 T := by unfold T; fun_prop
  have hi (x) (hx : x ∈ closedBall (0:E) 1) : T x ∈ ball (0:E) 1 := by
    have h := norm_add_le z ((1/2:ℝ) • x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
    apply mem_ball_zero_iff.mpr
    unfold T
    linarith only [h,mem_ball_zero_iff.mp hz,mem_closedBall_zero_iff.mp hx]
  have hG' := rescale_operator hG 0 (by norm_num : (0:ℝ) < 4)
  have hH (x : E) : hessian e w x = (1/2:ℝ)^2 • hessian e u (T x) := by
    ext i j
    change Jet.d2 (fun y ↦ u (z + (1/2:ℝ) • y)) x (e i) (e j) = _
    rw [shifted_d2]
    rfl
  have hw := hek _ hG' w (fun x hx ↦ hb _ (ball_subset_closedBall (hi x hx))) (by
    intro x hx
    obtain ⟨hc,he⟩ := hu _ (hi x (ball_subset_closedBall hx))
    refine ⟨hc.comp x hT.contDiffAt,?_⟩
    rw [hH,smul_smul,show (4:ℝ)*(1/2)^2 = 1 by norm_num,one_smul,zero_add,he,hG.1]
    norm_num)
  have hc (x) : Jet.d2 w x = (1/2:ℝ)^2 • Jet.d2 u (T x) := shifted_d2 u z (1/2) x
  have hz' : T 0 = z := by simp [T]
  have hh (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Y) :
      ‖(1/2:ℝ)^2 • z‖ = (1/2:ℝ)^2 * ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh₂ (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x y : Y) :
      ‖(1/2:ℝ)^2 • x - (1/2:ℝ)^2 • y‖ = (1/2:ℝ)^2 * ‖x-y‖ := by
    rw [← smul_sub,hh Y]
  constructor
  · have h := hw.1
    rw [hc,hz',hh (E →L[ℝ] E →L[ℝ] ℝ)] at h
    linarith
  intro y hy
  let x := (2:ℝ) • (y-z)
  have hx : ‖x‖ = 2*‖y-z‖ := by
    unfold x
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (two_pos : (0:ℝ)<2)]
  have he : T x = y := by unfold T x; module
  have h := hw.2 x (mem_ball_zero_iff.mpr (by linarith))
  rw [hc,hc,he,hz',hh₂ (E →L[ℝ] E →L[ℝ] ℝ),
    hx,Real.mul_rpow (by norm_num) (norm_nonneg _)] at h
  linarith only [h]

/-- The full interior Hessian bound and two-centre Hölder seminorm on
the half-ball. All constants and the exponent precede the equation. -/
theorem classical_ek_interior (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
      ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
      ∀ u : E → ℝ, (∀ y ∈ closedBall (0:E) 1, |u y| ≤ 1) →
        (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
        ∀ y ∈ ball (0:E) (1/2), ‖Jet.d2 u y‖ ≤ D ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D * ‖y-z‖^ν := by
  obtain ⟨D,ν,hD,hν,hk⟩ := classical_ek (d := d) hl hL
  let K := max (4*D) (max (4*D*(2:ℝ)^ν) (8*D/(1/4:ℝ)^ν))
  refine ⟨K,ν,lt_of_lt_of_le (by positivity : 0 < 4*D) (le_max_left _ _),hν,?_⟩
  intro G hG u hb hu y hy
  have h := ek_recenter hk hG hb hu
  refine ⟨(h y hy).1.trans (le_max_left _ _),?_⟩
  intro z hz
  rcases lt_or_ge ‖y-z‖ (1/4) with ht|ht
  · exact ((h z hz).2 y ht).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  have hK : 8*D/(1/4:ℝ)^ν ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hp : 0 < (1/4:ℝ)^ν := by positivity
  have hsub (Y : Type w) [NormedAddCommGroup Y] (x y : Y) : ‖x-y‖ ≤ ‖x‖+‖y‖ := norm_sub_le x y
  calc
    _ ≤ ‖Jet.d2 u y‖ + ‖Jet.d2 u z‖ := hsub (E →L[ℝ] E →L[ℝ] ℝ) _ _
    _ ≤ 8*D := by linarith only [(h y hy).1,(h z hz).1]
    _ ≤ K*(1/4:ℝ)^ν := (div_le_iff₀ hp).mp hK
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) ht hν.le)
      ((by positivity : 0 ≤ 8*D/(1/4:ℝ)^ν).trans hK)

end MAKH.Frozen
