module

public import MAKH.JetTaylor

@[expose] public section

/-! Closing the Taylor and equicontinuity steps once the local quadratic
approximants in (4.2) have been constructed. Only the actual approximation
on balls, a summable error, and successive Hessian increments are used. -/

noncomputable section
open Filter Metric Set Topology
open scoped ContDiff
namespace MAKH.Jet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : E} {u : E → ℝ} {s τ a : ℝ}

/-- The sharp numerical factor in the manuscript before polarization. -/
theorem common_ball {c d : ℝ} {L M : E →L[ℝ] ℝ}
    {A B : E →L[ℝ] E →L[ℝ] ℝ} (hs : 0 < s) (hd : dist x y ≤ s/2)
    (hx : ∀ z ∈ ball x s, |u z - poly x c L A z| ≤ a*s^2)
    (hy : ∀ z ∈ ball y s, |u z - poly y d M B z| ≤ a*s^2)
    (v : E) (hv : ‖v‖ ≤ 1) : |(A-B) v v| ≤ 128*a := by
  rw [show 128*a = 64*(2*a) by ring]
  apply central_bound (x := x) (p := x) (q := y) (c := c) (d := d) (L := L) (M := M) hs _ v hv
  intro z hz
  have hzx := mem_ball.mp hz
  have h1 := hx z (mem_ball.mpr (by linarith))
  have h2 := hy z (mem_ball.mpr (by linarith [dist_triangle z x y]))
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem hessian_comparison {c ε : ℝ} {L : E →L[ℝ] ℝ} {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hε : 0 < ε) (hu : ∀ z ∈ ball x s, ContDiffAt ℝ 2 u z)
    (hA : ∀ v w, A v w = A w v)
    (hx : ∀ z ∈ ball x s, |u z - poly x c L A z| ≤ a*s^2)
    (ho : ∀ z ∈ ball x s, ‖d2 u z - d2 u x‖ ≤ ε) :
    ‖A - d2 u x‖ ≤ 128 * (a+ε) := by
  rw [show 128*(a+ε) = 2*(64*(a+ε)) by ring]
  refine bilinear_bound (by positivity) (fun v w => ?_) (fun v hv => ?_)
  · have hb : d2 u x v w = d2 u x w v :=
      (hu x (mem_ball_self hs)).isSymmSndFDerivAt (by simp) v w
    simp only [_root_.sub_apply,hA v w,hb]
  · apply central_bound (x := x) (p := x) (q := x) (c := c) (L := L)
      (d := u x) (M := fderiv ℝ u x) hs _ v hv
    intro z hz
    have hz' : z ∈ ball x s := mem_ball.mpr (by linarith [mem_ball.mp hz])
    have h1 := abs_le.mp (hx z hz')
    have h2 := abs_le.mp (taylor_error hs hε.le hu ho z hz')
    rw [abs_le]
    constructor <;> linarith

theorem jet_tail {a c : ℕ → ℝ} {L : ℕ → E →L[ℝ] ℝ}
    {A : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {D : ℝ}
    (hs : 0 < s) (ht : 0 < τ) (ht1 : τ < 1) (ha : ∀ i, 0 ≤ a i) (hS : Summable a)
    (hu : ∀ z ∈ ball x s, ContDiffAt ℝ 2 u z)
    (hsym : ∀ i v w, A i v w = A i w v)
    (hp : ∀ i z, z ∈ ball x (s*τ^i) → |u z - poly x (c i) (L i) (A i) z| ≤ a i*(s*τ^i)^2)
    (hstep : ∀ i, ‖A (i+1) - A i‖ ≤ D*a i) :
    Tendsto A atTop (𝓝 (d2 u x)) ∧
    ∀ i, ‖d2 u x - A i‖ ≤ D * ∑' j, a (i+j) := by
  have hc : ContinuousAt (d2 u) x :=
    ((hu x (mem_ball_self hs)).fderiv_right (m:=1) le_rfl).continuousAt_fderiv (by simp)
  have hlim : Tendsto A atTop (𝓝 (d2 u x)) := by
    refine iteration_tendsto (P:=A) (B:=d2 u) (y:=x) (s:=s) (K:=128) hS (by norm_num) ht ht1 hc ?_
    intro i ε hε hosc
    apply hessian_comparison (by positivity : 0 < s*τ^i) (ha i) hε _ (hsym i) (hp i) hosc
    exact fun z hz => hu z (ball_subset_ball (mul_le_of_le_one_right hs.le
      (pow_le_one₀ ht.le ht1.le)) hz)
  refine ⟨hlim,fun i => ?_⟩
  rw [← dist_eq_norm (d2 u x) (A i), dist_comm, ← tsum_mul_left]
  exact dist_le_tsum_of_dist_le_of_tendsto _ (fun j => by
    rw [dist_comm,dist_eq_norm (A (j+1)) (A j)]; exact hstep j) (hS.mul_left D) hlim i

theorem jets_equicontinuous {S : Set E} {a : ℕ → ℝ} {D : ℝ}
    (hs : 0 < s) (ht : 0 < τ) (ht1 : τ < 1) (ha : ∀ i, 0 ≤ a i) (hS : Summable a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : E → ℝ) (c : E → ℕ → ℝ) (L : E → ℕ → E →L[ℝ] ℝ)
      (A : E → ℕ → E →L[ℝ] E →L[ℝ] ℝ),
      (∀ x ∈ S, ∀ z ∈ ball x s, ContDiffAt ℝ 2 u z) →
      (∀ x ∈ S, ∀ i v w, A x i v w = A x i w v) →
      (∀ x ∈ S, ∀ i z, z ∈ ball x (s*τ^i) →
        |u z - poly x (c x i) (L x i) (A x i) z| ≤ a i*(s*τ^i)^2) →
      (∀ x ∈ S, ∀ i, ‖A x (i+1) - A x i‖ ≤ D*a i) →
      ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ δ → ‖d2 u x - d2 u y‖ < ε := by
  have htend : Tendsto (fun i => ∑' j, a (i+j)) atTop (𝓝 0) := by
    simpa only [add_comm] using tendsto_sum_nat_add a
  have hzero : Tendsto (fun i => 2 * (D * ∑' j, a (i+j)) + 256*a i) atTop (𝓝 0) := by
    simpa using ((htend.const_mul D).const_mul 2).add (hS.tendsto_atTop_zero.const_mul 256)
  obtain ⟨i,hi⟩ := (hzero.eventually (gt_mem_nhds hε)).exists
  refine ⟨s*τ^i/2,by positivity,?_⟩
  intro f c L A hu hsym hp hstep x hx y hy hd
  have htail z hz := (jet_tail hs ht ht1 ha hS (hu z hz) (hsym z hz) (hp z hz)
    (hstep z hz)).2 i
  have hab : ‖A x i - A y i‖ ≤ 2 * (128 * a i) := by
    refine bilinear_bound (by have := ha i; positivity) (fun v w => ?_)
      (common_ball (by positivity) hd (hp x hx i) (hp y hy i))
    simp only [_root_.sub_apply,hsym x hx i v w,hsym y hy i v w]
  rw [← dist_eq_norm (A x i) (A y i)] at hab
  rw [← dist_eq_norm (d2 f x) (d2 f y)]
  have h1 := htail x hx
  have h2 := htail y hy
  rw [← dist_eq_norm (d2 f x) (A x i)] at h1
  rw [← dist_eq_norm (d2 f y) (A y i)] at h2
  change 2 * (D * ∑' j, a (i+j)) + 256*a i < ε at hi
  linarith only [hi,h1,h2,hab,dist_triangle (d2 f x) (A x i) (d2 f y),
    dist_triangle (A x i) (A y i) (d2 f y),dist_comm (d2 f y) (A y i)]

end MAKH.Jet
