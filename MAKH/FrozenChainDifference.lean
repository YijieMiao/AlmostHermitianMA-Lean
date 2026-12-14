module

public import MAKH.FrozenChainPucci

@[expose] public section

open Matrix Metric Set Filter Topology
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype d] [DecidableEq d]

/-- The simultaneous domain for both translates. -/
def translatedDomain (h : V) : Set V :=
  {y | h+y ∈ ball (0:V) 1 ∧ -h+y ∈ ball (0:V) 1}

omit [Fintype d] [DecidableEq d] [InnerProductSpace ℝ V] in
theorem translatedDomain_open (h : V) : IsOpen (translatedDomain h) :=
  (isOpen_ball.preimage (continuous_const.add continuous_id)).inter
    (isOpen_ball.preimage (continuous_const.add continuous_id))

omit [Fintype d] [DecidableEq d] in
/-- Concavity preserves the upper inequality for the average of two
translates, with the same compact uniform approximation property. -/
theorem translated_average (e : d → V) {G : Matrix d d ℝ → ℝ}
    (hc : ConcaveOn ℝ univ G) {u : V → ℝ} (hu : SmoothApprox e G u)
    (h : V) (K : Set V) (hk : K ⊆ translatedDomain h) (ht : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : V → ℝ, ∀ y ∈ K, ContDiffAt ℝ 2 w y ∧ 0 ≤ G (hessian e w y) ∧
      |w y - (u (h+y) + u (-h+y))/2| < ε := by
  let A : V → V := fun y => h+y
  let B : V → V := fun y => -h+y
  have hA : ContDiff ℝ 2 A := by unfold A; fun_prop
  have hB : ContDiff ℝ 2 B := by unfold B; fun_prop
  have hsub : A '' K ∪ B '' K ⊆ ball (0:V) 1 := by
    rintro _ (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · exact (hk hz).1
    · exact (hk hz).2
  obtain ⟨g,hg⟩ := hu _ hsub
    ((ht.image hA.continuous).union (ht.image hB.continuous)) ε hε
  let f := fun y => g (h+y)
  let r := fun y => g (-h+y)
  refine ⟨(1/2:ℝ) • f + (1/2:ℝ) • r,?_⟩
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := hg (A y) (Or.inl (mem_image_of_mem A hy))
  obtain ⟨h₄,h₅,h₆⟩ := hg (B y) (Or.inr (mem_image_of_mem B hy))
  have hf : ContDiffAt ℝ 2 ((1/2:ℝ) • f) y :=
    (h₁.comp y hA.contDiffAt).const_smul (1/2:ℝ)
  have hr : ContDiffAt ℝ 2 ((1/2:ℝ) • r) y :=
    (h₄.comp y hB.contDiffAt).const_smul (1/2:ℝ)
  refine ⟨hf.add hr,?_,?_⟩
  · rw [Perron.hessian_add e hf hr,Perron.hessian_smul,Perron.hessian_smul]
    unfold f r
    rw [translated_hessian,translated_hessian]
    have hconc := hc.2 (mem_univ (hessian e g (A y))) (mem_univ (hessian e g (B y)))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    exact (show 0 ≤ (1/2:ℝ) • G (hessian e g (A y)) +
      (1/2:ℝ) • G (hessian e g (B y)) from add_nonneg
        (smul_nonneg (by norm_num) h₂) (smul_nonneg (by norm_num) h₅)).trans hconc
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,f,r]
    unfold A at h₃
    unfold B at h₆
    rw [abs_lt] at h₃ h₆ ⊢
    constructor <;> linarith only [h₃,h₆]

variable [FiniteDimensional ℝ V]

/-- Any positive multiple of a second translation difference is an upper
Pucci viscosity subsolution on the common domain. The factors may in
particular be inverse squared step lengths. No differentiation of u is used. -/
theorem pucci_second_difference (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {u : V → ℝ} (hu : ContinuousOn u (ball 0 1))
    (ht : Perron.IsSupersolution e G u) (ha : SmoothApprox e G u)
    (h : V) {a : ℝ} (hpos : 0 < a) {x : V} (hx : x ∈ ball (0:V) 1)
    (hplus : x+h ∈ ball (0:V) 1) (hminus : x-h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x)
    (hm : IsLocalMax ((fun y => a*(u (y+h) + u (y-h) - 2*u y)) - q) x) :
    PucciUpper l L (hessian e q x) := by
  let v := fun y => (u (h+y) + u (-h+y))/2
  have hx' : x ∈ translatedDomain h := by
    exact ⟨by rwa [add_comm],by rwa [add_comm,← sub_eq_add_neg]⟩
  have hc : 0 < 2*a := mul_pos two_pos hpos
  let t := (2*a)⁻¹ • q
  have hid (y : V) :
      2*a*(v y - u y - t y) = a*(u (y+h) + u (y-h) - 2*u y) - q y := by
    unfold v t
    rw [Pi.smul_apply,smul_eq_mul,mul_sub,mul_inv_cancel_left₀ hc.ne',
      add_comm h,add_comm (-h),← sub_eq_add_neg]
    ring
  have hloc : IsLocalMax (v-u-t) x := by
    filter_upwards [hm] with y hy
    change v y - u y - t y ≤ v x - u x - t x
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [hid,hid]
    exact hy
  have hp := pucci_difference e hl hG hx hu ht ((translatedDomain_open h).mem_nhds hx')
    (translated_average e hG.2.2.1 ha h) (hq.const_smul (2*a)⁻¹) hloc
  have hsm := hp.smul hc
  change PucciUpper l L ((2*a) • hessian e ((2*a)⁻¹ • q) x) at hsm
  rwa [Perron.hessian_smul,smul_inv_smul₀ hc.ne'] at hsm

/-- The translated first difference satisfies the two extremal inequalities.
The second one uses the shift in the opposite direction. -/
theorem pucci_first_difference (e : OrthonormalBasis d ℝ V)
    {G : Matrix d d ℝ → ℝ} {l L : ℝ} (hl : 0 < l) (hG : UnitOperator l L G)
    {u : V → ℝ} (hu : ContinuousOn u (ball 0 1))
    (ht : Perron.IsSupersolution e G u) (ha : SmoothApprox e G u)
    (h : V) {x : V} (hx : x ∈ ball (0:V) 1)
    (hplus : x+h ∈ ball (0:V) 1)
    (q : V → ℝ) (hq : ContDiffAt ℝ 2 q x) :
    (IsLocalMax ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (hessian e q x)) ∧
    (IsLocalMin ((fun y => u (y+h) - u y) - q) x → PucciUpper l L (-hessian e q x)) := by
  have ht' (k y : V) (hy : y ∈ ball (0:V) 1) (hky : k+y ∈ ball (0:V) 1)
      (t : V → ℝ) (hreg : ContDiffAt ℝ 2 t y)
      (hm : IsLocalMax ((fun z => u (k+z))-u-t) y) :
      PucciUpper l L (hessian e t y) := by
    let T := fun z : V => k+z
    have hc : Continuous T := by unfold T; fun_prop
    have hT : ContDiff ℝ 2 T := by unfold T; fun_prop
    have hS : T ⁻¹' ball (0:V) 1 ∈ 𝓝 y := hc.continuousAt (isOpen_ball.mem_nhds hky)
    refine pucci_difference e hl hG hy hu ht hS ?_ hreg hm
    intro K hK hcomp ε hε
    obtain ⟨w,hw⟩ := ha (T '' K) (image_subset_iff.mpr hK) (hcomp.image hc) ε hε
    refine ⟨fun z => w (k+z),?_⟩
    intro z hz
    obtain ⟨hd,he,hb⟩ := hw (T z) (mem_image_of_mem T hz)
    rw [translated_hessian]
    exact ⟨hd.comp z hT.contDiffAt,he,hb⟩
  constructor
  · intro hm
    apply ht' h x hx (by rwa [add_comm]) q hq
    filter_upwards [hm] with y hy
    simpa only [Pi.sub_apply,add_comm h] using hy
  · intro hm
    let t := fun z => -q (-h+z)
    have hinv : -h + (x+h) = x := by abel
    have hreg : ContDiffAt ℝ 2 t (x+h) :=
      (show ContDiffAt ℝ 2 (-q) (-h + (x+h)) by rw [hinv]; exact hq.neg).comp
        _ (contDiffAt_const.add contDiffAt_id)
    have hcont : Tendsto (fun z : V => -h+z) (𝓝 (x+h)) (𝓝 x) := by
      have htmp : Continuous (fun z : V => -h+z) := by fun_prop
      simpa only [hinv] using htmp.tendsto (x+h)
    have hloc : IsLocalMax ((fun z => u (-h+z))-u-t) (x+h) := by
      filter_upwards [hcont.eventually hm] with y hy
      change u (x+h) - u x - q x ≤ u (-h+y+h) - u (-h+y) - q (-h+y) at hy
      rw [show -h+y+h = y by abel] at hy
      change u (-h+y) - u y - -q (-h+y) ≤ u (-h+(x+h)) - u (x+h) - -q (-h+(x+h))
      rw [hinv]
      linarith only [hy]
    have hres := ht' (-h) (x+h) hplus (by rwa [hinv]) t hreg hloc
    change PucciUpper l L (hessian e (fun z => (-q) (-h+z)) (x+h)) at hres
    rwa [translated_hessian,hinv,Perron.hessian_neg] at hres

end MAKH.Frozen
