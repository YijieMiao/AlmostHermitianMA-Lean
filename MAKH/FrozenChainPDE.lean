module

public import MAKH.FrozenImprove
public import MAKH.FrozenUnit
public import MAKH.JetOverlap

@[expose] public section

open Matrix Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace MAKH.Frozen

universe u
variable {d ι : Type*} {V : Type u} [Fintype d] [DecidableEq d]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Constant coefficient operator on the normalized unit problem in MA §4.1.
Its values off the symmetric subspace are not used by the equation. -/
def UnitOperator (l L : ℝ) (G : Matrix d d ℝ → ℝ) : Prop :=
  G 0 = 0 ∧ Continuous G ∧ ConcaveOn ℝ univ G ∧
    ∀ Q N : Matrix d d ℝ, N.PosSemidef →
      l * N.trace ≤ G (Q + N) - G Q ∧ G (Q + N) - G Q ≤ L * N.trace

/-- External PDE statement required here. Existence for the Dirichlet problem
with continuous boundary data, in its interior classical form. Interior C²
regularity would follow from viscosity existence and interior Evans–Krylov.
No quantitative bound, iteration, or approximation is included. -/
def DirichletOnUnit (e : OrthonormalBasis d ℝ V) (l L : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
  ∀ w : V → ℝ, ContinuousOn w (closedBall 0 1) →
  ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
    (∀ y, ‖y‖ = 1 → w y = v y) ∧
    (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0)

/-- The portion of the normalized interior estimate used in MA L1840–1851.
D and ν are fixed before the operator, boundary data, or solution. -/
def EKOnUnit (e : OrthonormalBasis d ℝ V) (l L D ν : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
  ∀ v : V → ℝ, (∀ y ∈ closedBall (0:V) 1, |v y| ≤ 1) →
    (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y ∧ G (hessian e v y) = 0) →
    ‖Jet.d2 v 0‖ ≤ D ∧
    (∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D * ‖y‖^ν)

omit [DecidableEq d] [Fintype d] in
/-- Hessian rescaling for arbitrary real amplitudes. -/
theorem amplitude_hessian (v : V → ℝ) (a : ℝ) (x : V) :
    Jet.d2 (a • v) x = a • Jet.d2 v x := by
  unfold Jet.d2
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := v) a,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ v) a]
  rfl

variable [Nonempty d] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

/-- Construct one comparison from the two external unit-ball statements.
The boundary data and the radius are arbitrary. In the zero-amplitude case no
rescaling or interior estimate is used. -/
theorem comparison_exists (e : OrthonormalBasis d ℝ V)
    {κ η D ν : ℝ}
    (hd : DirichletOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)))
    (hek : EKOnUnit e (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) D ν)
    (E : Matrix ι ι ℂ) {W : Matrix d ι ℂ}
    (hκ : 0 < κ) (h₁ : κ ≤ 1) (hη : 0 < η)
    (hw : (gram W).map Complex.ofReal ∈ window d η)
    (u P : V → ℝ) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hu : ContinuousOn u (closedBall 0 s)) (hp : ContinuousOn P (closedBall 0 s))
    (hb : ∀ x ∈ ball (0:V) s, |u x - P x| ≤ a * s^2) :
    let F := op κ E W
    let H := hessian e P 0
    ∃ v : V → ℝ, ContinuousOn v (closedBall 0 1) ∧
      (∀ y, ‖y‖ = 1 → (u (s • y) - P (s • y)) / s^2 = v y) ∧
      (∀ y ∈ ball (0:V) 1, ContDiffAt ℝ 2 v y) ∧
      (∀ y ∈ ball (0:V) 1, F (H + hessian e v y) = F H) ∧
      (∀ y ∈ closedBall (0:V) 1, |v y| ≤ a) ∧
      ‖Jet.d2 v 0‖ ≤ D*a ∧
      (∀ y ∈ ball (0:V) (1/2), ‖Jet.d2 v y - Jet.d2 v 0‖ ≤ D*a*‖y‖^ν) := by
  intro F H
  let G := fun N => F (H + N) - F H
  have hG : UnitOperator (κ * (η/2)) (κ⁻¹ * (η⁻¹/2)) G := by
    simpa only [UnitOperator, G, F, one_smul,div_one] using
      normalized_operator hκ h₁ E hw H one_pos
  let w := fun y : V => (u (s • y) - P (s • y)) / s^2
  have hm : MapsTo (fun y => s • y) (closedBall (0:V) 1) (closedBall 0 s) := by
    intro y hy
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (by simpa using hy)
  have hc : ContinuousOn w (closedBall 0 1) :=
    ((hu.sub hp).comp (continuous_const.smul continuous_id).continuousOn hm).div_const _
  obtain ⟨v,hv,hbdy,hsol⟩ := hd G hG w hc
  have hreg (y) (hy : y ∈ ball (0:V) 1) := (hsol y hy).1
  have he (y) (hy : y ∈ ball (0:V) 1) : F (H + hessian e v y) = F H :=
    sub_eq_zero.mp (hsol y hy).2
  obtain ⟨hamp,hzero,hunit⟩ := unit_problem e E hκ h₁ hη hw 0 u P v hs hu hp hb hv hreg
    (fun y hy => by simpa only [zero_add] using hbdy y hy) he
  refine ⟨v,hv,hbdy,hreg,he,hamp,?_⟩
  have hn (Y : Type u) [NormedAddCommGroup Y] : ‖(0:Y)‖ = 0 := norm_zero
  rcases ha.eq_or_lt with hz|hpos
  · have hh := (hzero hz.symm).2
    have ht := hh 0 (mem_ball_self one_pos)
    constructor
    · rw [ht,hn (V →L[ℝ] V →L[ℝ] ℝ),← hz,mul_zero]
    · intro y hy
      rw [hh y (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hy),ht,sub_zero,hn (V →L[ℝ] V →L[ℝ] ℝ),
        ← hz,mul_zero,zero_mul]
  · obtain ⟨hamp',hsol',hg⟩ := hunit hpos
    obtain ⟨hess,hmod⟩ := hek (fun N => (F (H + a • N) - F H) / a) hg (a⁻¹ • v) hamp' hsol'
    have normeq (x) : Jet.d2 v x = a • Jet.d2 (a⁻¹ • v) x := by
      rw [amplitude_hessian,smul_inv_smul₀ hpos.ne']
    have hh (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z : Y) :
        ‖a • z‖ = a * ‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
    have hh₂ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x y : Y) :
        ‖a • x - a • y‖ = a * ‖x-y‖ := by rw [← smul_sub,hh Y]
    constructor
    · rw [normeq 0,hh (V →L[ℝ] V →L[ℝ] ℝ),mul_comm D]
      exact mul_le_mul_of_nonneg_left hess ha
    · intro y hy
      rw [normeq y,normeq 0,hh₂ (V →L[ℝ] V →L[ℝ] ℝ),mul_comm D,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmod y hy) ha

end MAKH.Frozen
