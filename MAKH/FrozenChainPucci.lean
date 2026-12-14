module

public import MAKH.FrozenChainSmooth

@[expose] public section

open Matrix Metric Set Filter Topology
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype d] [DecidableEq d]

/-- The upper extremal inequality, tested against every decomposition as a
difference of two positive semidefinite matrices. This includes the spectral
positive and negative parts without requiring choices of eigenvectors. -/
def PucciUpper (l L : ℝ) (H : Matrix d d ℝ) : Prop :=
  ∀ P N : Matrix d d ℝ, P.PosSemidef → N.PosSemidef → H = P-N →
    0 ≤ L * P.trace - l * N.trace

private noncomputable def mass (A : Matrix d d ℝ) : ℝ := ∑ i, ∑ j, |A i j|

private theorem perturbation (A : Matrix d d ℝ) (ha : A.IsHermitian) :
    (mass A • (1 : Matrix d d ℝ) - A).PosSemidef := by
  have hm : 0 ≤ mass A := by unfold mass; positivity
  have hp := Matrix.PosSemidef.one.smul (n := d) (R := ℝ) hm
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.isHermitian.sub ha,?_⟩
  intro x
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,Matrix.smul_mulVec,
    Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  have hb (i : d) : |x i| ^ 2 ≤ x ⬝ᵥ x := by
    rw [sq_abs,sq]
    exact Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have he (i j : d) : x i * (A i j * x j) ≤ |A i j| * (x ⬝ᵥ x) := by
    have ht : |x i| * |x j| ≤ x ⬝ᵥ x := by
      linarith only [hb i,hb j,sq_nonneg (|x i| - |x j|)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  change x i * ∑ j, A i j * x j ≤ _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => he i j

/-- Any level-crossing pair obeys the exact two-sided ellipticity slope
constraint. A continuous matrix error is retained for passage to a contact. -/
private theorem pucci_perturbed {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l)
    (hG : UnitOperator l L G) {A B H : Matrix d d ℝ}
    (ha : 0 ≤ G A) (hb : G B ≤ 0) (hs : H.IsHermitian)
    (he : H = A-B) (P N : Matrix d d ℝ) (hp : P.PosSemidef) (hn : N.PosSemidef) :
    0 ≤ L * P.trace - l * N.trace + L * (mass (H-(P-N)) * Fintype.card d) := by
  let D := H - (P-N)
  have hD : D.IsHermitian := hs.sub (hp.isHermitian.sub hn.isHermitian)
  have herr := perturbation D hD
  have hm : 0 ≤ mass D := by unfold mass; positivity
  have hm' : (mass D • (1 : Matrix d d ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hm
  have h₁ := (hG.2.2.2 A _ hn).1
  have h₂ := (hG.2.2.2 B _ (hp.add hm')).2
  have h₃ := (hG.2.2.2 (A+N) _ herr).1
  have heq : A + N + (mass D • (1 : Matrix d d ℝ) - D) = B + (P + mass D • 1) := by
    have hD' : D = A-B-(P-N) := by unfold D; rw [he]
    calc
      _ = A + N + (mass D • (1 : Matrix d d ℝ) - (A-B-(P-N))) := by
        rw [show mass D • (1 : Matrix d d ℝ) - D = mass D • 1 - (A-B-(P-N)) from
          congrArg (fun z => mass D • 1 - z) hD']
      _ = _ := by abel
  rw [heq] at h₃
  rw [trace_add,trace_smul,trace_one,smul_eq_mul] at h₂
  change 0 ≤ L * P.trace - l * N.trace + L * (mass D * Fintype.card d)
  linarith only [ha,hb,h₁,h₂,h₃,mul_nonneg hl.le herr.trace_nonneg]

omit [Fintype d] [DecidableEq d] in
private theorem hermitian_hessian (e : d → V) {u : V → ℝ} {x : V} (hu : ContDiffAt ℝ 2 u x) :
    (hessian e u x).IsHermitian := by
  ext i j
  rw [conjTranspose_apply,star_trivial]
  exact hu.isSymmSndFDerivAt (by simp) (e j) (e i)

variable [FiniteDimensional ℝ V]

/-- If v is locally approximable by smooth subsolutions while u is a
viscosity supersolution, the difference v-u satisfies the upper Pucci test.
Only the approximant side has a differentiability input. -/
theorem pucci_difference (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {u v q : V → ℝ} {x : V} (hx : x ∈ ball (0:V) 1)
    (hu : ContinuousOn u (ball 0 1)) (ht : Perron.IsSupersolution e G u)
    {S : Set V} (hs : S ∈ 𝓝 x)
    (hv : ∀ K : Set V, K ⊆ S → IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ w : V → ℝ, ∀ y ∈ K, ContDiffAt ℝ 2 w y ∧ 0 ≤ G (hessian e w y) ∧ |w y - v y| < ε)
    (hq : ContDiffAt ℝ 2 q x) (hm : IsLocalMax (v-u-q) x) :
    PucciUpper l L (hessian e q x) := by
  intro P N hp hn he
  by_contra! hneg
  let F := fun M : Matrix d d ℝ => L*P.trace - l*N.trace +
    L*(mass (M-(P-N)) * Fintype.card d)
  have hF : Continuous F := by unfold F mass; fun_prop
  have hneg' : F (hessian e q x) < 0 := by simpa [F,he,mass] using hneg
  let H := fun a : ℝ => hessian e q x + (2*a) • (1 : Matrix d d ℝ)
  have hc : Continuous H := by unfold H; fun_prop
  have h₀ : (F ∘ H) 0 < 0 := by simpa [H] using hneg'
  have hne : ∀ᶠ a in 𝓝[>] (0:ℝ), F (H a) < 0 :=
    ((hF.comp hc).continuousAt.eventually_lt continuousAt_const h₀).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hfa⟩ := (hpos.and hne).exists
  let t := q + Perron.quad x a
  have htx : ContDiffAt ℝ 2 t x := hq.add (Perron.quad_smooth _ _).contDiffAt
  have hvx : F (hessian e t x) < 0 := by
    unfold t
    rw [Perron.hessian_add e hq (Perron.quad_smooth _ _).contDiffAt,Perron.quad_hessian]
    exact hfa
  have hloc : ∀ᶠ y in 𝓝 x, y ∈ S ∧ y ∈ ball (0:V) 1 ∧ ContDiffAt ℝ 2 t y ∧
      F (hessian e t y) < 0 ∧ v y - u y - q y ≤ v x - u x - q x := by
    have hf := (hF.continuousAt.comp (Perron.continuousAt_hessian e htx)).eventually_lt
      continuousAt_const hvx
    filter_upwards [hs,isOpen_ball.mem_nhds hx,htx.eventually (by simp),hf,hm] with y h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hloc
  obtain ⟨w,hw⟩ := hv (closedBall x r) (fun _ hy => (hball hy).1)
    (isCompact_closedBall _ _) (a*r^2/3) (by positivity)
  have hcw : ContinuousOn w (closedBall x r) := fun y hy =>
    (hw y hy).1.continuousAt.continuousWithinAt
  have hct : ContinuousOn t (closedBall x r) := fun y hy =>
    (hball hy).2.2.1.continuousAt.continuousWithinAt
  have hcu : ContinuousOn u (closedBall x r) := hu.mono (fun _ hy => (hball hy).2.1)
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) ((hcw.sub hcu).sub hct)
  rcases (mem_closedBall.mp hz).lt_or_eq with hi|hi
  · have hmax' : IsLocalMax (w-u-t) z :=
      hmax.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball.mpr hi))
    have hmin : IsLocalMin (u-(w-t)) z := by
      filter_upwards [hmax'] with y hy
      change w y - u y - t y ≤ w z - u z - t z at hy
      change u z - (w z - t z) ≤ u y - (w y - t y)
      linarith only [hy]
    have htz := (hball hz).2.2.1
    have hwz := (hw z hz).1
    have hsup := ht z (hball hz).2.1 (w-t) (hwz.sub htz) hmin
    rw [hessian_sub e hwz htz] at hsup
    exact (hball hz).2.2.2.1.not_ge (pucci_perturbed hl hG (hw z hz).2.1 hsup
      (hermitian_hessian e htz) (by abel) P N hp hn)
  · have hb : w x - u x - t x ≤ w z - u z - t z := hmax (mem_closedBall_self hr.le)
    rw [dist_eq_norm] at hi
    simp only [t,Pi.add_apply,Perron.quad,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,add_zero,hi] at hb
    have hx' := abs_lt.mp (hw x (mem_closedBall_self hr.le)).2.2
    have hz' := abs_lt.mp (hw z hz).2.2
    linarith only [hb,hx',hz',(hball hz).2.2.2.2,show 0 < a*r^2 by positivity]

omit [DecidableEq d] in
theorem PucciUpper.smul {l L : ℝ} {A : Matrix d d ℝ} (hp : PucciUpper l L A)
    {a : ℝ} (ha : 0 < a) : PucciUpper l L (a • A) := by
  intro P N hP hN he
  have h : A = a⁻¹ • P - a⁻¹ • N := by
    rw [← smul_sub,← he,inv_smul_smul₀ ha.ne']
  have ht := hp _ _ (hP.smul (inv_pos.mpr ha).le) (hN.smul (inv_pos.mpr ha).le) h
  rw [trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at ht
  have hv := mul_nonneg ha.le ht
  rw [mul_sub,mul_left_comm a L,mul_left_comm a l,mul_inv_cancel_left₀ ha.ne',
    mul_inv_cancel_left₀ ha.ne'] at hv
  exact hv

end MAKH.Frozen
