module

public import MAKH.PerronSmoothDirichlet
public import MAKH.PerronCorrect
public import MAKH.PerronEK

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

namespace Smooth

variable [Fintype d]


theorem zoom_approx {e : d → V} (hl : 0 < l) (hG : Frozen.UnitOperator l L G)
    (hu : SmoothApprox e G u)
    {P : V → ℝ} (hP : ContDiff ℝ 2 P) {H : Matrix d d ℝ}
    (hH : ∀ z, hessian e P z = H) (hzero : G H = 0)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hin : ball x r ⊆ ball (0:V) 1) :
    let W := fun y ↦ (u (x+r • y) - P (x+r • y))/b
    let G' := fun M ↦ (G (H + (b/r^2) • M) - G H) / (b/r^2)
    SmoothApprox e G' W := by
  intro W G' K hK hKc ε hε
  let T := fun y ↦ x+r • y
  have hT : ContDiff ℝ 2 T := by unfold T; fun_prop
  have hsub : T '' K ⊆ ball (0:V) 1 := by
    rintro _ ⟨y,hy,rfl⟩
    exact hin (zoom_maps x hr (hK hy))
  obtain ⟨f,hf⟩ := hu _ hsub (hKc.image hT.continuous) (ε*b) (by positivity)
  let w := fun y ↦ (f (T y) - P (T y))/b
  refine ⟨w,?_⟩
  intro y hy
  obtain ⟨hc,hs,he⟩ := hf _ (mem_image_of_mem T hy)
  have hw : ContDiffAt ℝ 2 w y :=
    (((hc.sub hP.contDiffAt).comp y hT.contDiffAt).div_const b)
  refine ⟨hw,?_,?_⟩
  · obtain ⟨Q,hQ,hq,ht,_⟩ := rescale_test e P hP f x hr hb y w hw
    have hm : IsLocalMax (w-w) y := by
      rw [sub_self]
      exact Eventually.of_forall fun _ ↦ le_rfl
    have hi := classical_upper e hl (fun P N h ↦ (hG.2.2.2 P N h).1) hc hs hQ (ht hm)
    rw [hq,hH] at hi
    unfold G'
    rw [hzero,sub_zero]
    exact div_nonneg hi (by positivity)
  · change |(f (T y)-P (T y))/b - (u (T y)-P (T y))/b| < ε
    rwa [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hb,div_lt_iff₀ hb]

/-- A one-scale target involving only values of solutions which have smooth
subsolution approximants. The polynomial need not solve any equation. -/
def Flatness (e : d → V) (l L τ ν : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, Frozen.UnitOperator l L G →
  ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
    IsSubsolution e G u → IsSupersolution e G u → SmoothApprox e G u →
    (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
    ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ closedBall (0:V) τ,
        |u y - Jet.poly 0 c M A y| ≤ τ^ν / 4 * τ^2

variable [FiniteDimensional ℝ V] {e : d → V}

/-- A single reduction of the approximation error. The previous polynomial
is a solution of the original equation and the next one is too. -/
theorem flatness_step (hl : 0 < l) (hτ : 0 < τ) (htau : τ < 1)
    (hf : Flatness e l L τ ν) (hG : Frozen.UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) (hu : SmoothApprox e G u)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hin : ball x r ⊆ ball (0:V) 1)
    {c : ℝ} {M : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ} (hsym : ∀ v w, A v w = A w v)
    (he : G (coeff e A) = 0)
    (hbound : ∀ y ∈ ball x r, |u y - Jet.poly x c M A y| ≤ b) :
    ∃ (c' : ℝ) (M' : V →L[ℝ] ℝ) (A' : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A' v w = A' w v) ∧ G (coeff e A') = 0 ∧
      ∀ y ∈ ball x (r*τ), |u y - Jet.poly x c' M' A' y| ≤ b*(τ^ν * τ^2) := by
  let P := Jet.poly x c M A
  have hP : ContDiff ℝ 2 P := by unfold P Jet.poly; fun_prop
  have hq := zoom_solution hc hs ht hP (poly_matrix e x c M A hsym) he hr hb hin hbound
  have ha : 0 < b / r^2 := by positivity
  have hw := zoom_approx hl hG hu hP (poly_matrix e x c M A hsym) he hr hb hin
  have hG' := rescale_operator hG (coeff e A) ha
  obtain ⟨d',M',B,hB,hb'⟩ := hf _ hG' _ hq.1 hq.2.1 hq.2.2.1 hw hq.2.2.2
  obtain ⟨A',hA',he',hsmall⟩ := correct_poly e hG'.2.1 hq.1 hq.2.1 hq.2.2.1
    hτ htau (by positivity : 0 < τ^ν / 4) hB hb'
  rw [show 4 * (τ^ν / 4) = τ^ν by ring] at hsmall
  refine ⟨c+b*d', M+(b/r) • M', A+(b/r^2) • A', ?_, ?_, ?_⟩
  · intro v w
    simp only [_root_.add_apply,_root_.smul_apply,hsym v w,hA' v w]
  · change G (coeff e A + (b/r^2) • coeff e A') = 0
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he').resolve_right ha.ne')).trans he
  · intro y hy
    let z := r⁻¹ • (y-x)
    have hz : z ∈ ball (0:V) τ := by
      rw [mem_ball,dist_zero_right]
      unfold z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
      simpa only [mem_ball,dist_eq_norm] using hy
    have h := hsmall z (ball_subset_closedBall hz)
    change |(u (x+r • z) - P (x+r • z))/b - Jet.poly 0 d' M' A' z| ≤ _ at h
    rw [show x+r • z = y by unfold z; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]] at h
    rw [poly_update]
    change |u y - (P y + b * Jet.poly 0 d' M' A' z)| ≤ _
    rw [show u y - (P y + b * Jet.poly 0 d' M' A' z) =
      b * ((u y-P y)/b - Jet.poly 0 d' M' A' z) by field_simp; ring,
      abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left h hb.le

/-- Improvement at one fixed scale implies approximation at every geometric
scale. In particular the assertion does not assume any regularity of u. -/
theorem local_approximants (e : d → V) (hl : 0 < l) (hτ : 0 < τ) (ht : τ < 1/4) (_hν : 0 < ν)
    (hf : Flatness e l L τ ν) (hG : Frozen.UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u)
    (htest : IsSupersolution e G u) (hu : SmoothApprox e G u) {s a : ℝ} (hr : 0 < s) (ha : 0 < a)
    (hin : ball x s ⊆ ball (0:V) 1) (hb : ∀ y ∈ ball x s, |u y| ≤ a) (j : ℕ) :
    ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ ball x (s*τ^j),
        |u y - Jet.poly x c M A y| ≤ a * (τ^ν)^j * (τ^j)^2 := by
  have aux (i : ℕ) : ∃ (c : ℝ) (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ G (coeff e A) = 0 ∧ ∀ y ∈ ball x (s*τ^i),
        |u y - Jet.poly x c M A y| ≤ a * (τ^ν)^i * (τ^i)^2 := by
    induction i with
    | zero =>
      refine ⟨0,0,0,fun _ _ ↦ rfl,?_,?_⟩
      · exact hG.1
      · simpa [Jet.poly] using hb
    | succ i ih =>
      obtain ⟨c,M,A,hA,hzero,h⟩ := ih
      have hsub : ball x (s*τ^i) ⊆ ball (0:V) 1 :=
        (ball_subset_ball (mul_le_of_le_one_right hr.le
          (pow_le_one₀ hτ.le (by linarith only [ht] : τ ≤ 1)))).trans hin
      have hstep := flatness_step hl hτ (by linarith) hf hG hc hs htest hu (by positivity : 0 < s*τ^i)
        (by positivity : 0 < a * (τ^ν)^i * (τ^i)^2) hsub hA hzero h
      rw [pow_succ, pow_succ, ← mul_assoc s,
        show a * ((τ^ν)^i * τ^ν) * (τ^i * τ)^2 =
          a * (τ^ν)^i * (τ^i)^2 * (τ^ν * τ^2) by ring]
      exact hstep
  obtain ⟨c,M,A,hA,_,h⟩ := aux j
  exact ⟨c,M,A,hA,h⟩


variable [DecidableEq d] [Nonempty d]

/-- Uniform one-scale improvement implies both the classical Dirichlet problem
and the normalized interior estimates in the manuscript. -/
theorem pde_of_flatness (e : OrthonormalBasis d ℝ V)
    (hl : 0 < l) (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν)
    (hf : Flatness e l L τ ν) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν := by
  obtain ⟨D,hD,hjets⟩ := Frozen.all_jets (V := V) hτ ht hν
  refine ⟨D * 1 / (1/2:ℝ)^2 + D * 1 / ((1/2:ℝ)^(2+ν)), by positivity, ?_, ?_⟩
  · intro G hG w hw
    have hell := fun P N h ↦ (hG.2.2.2 P N h).1
    have hg := hw.mono sphere_subset_closedBall
    obtain ⟨v,hc,hb,hs,htest,ha'⟩ := dirichlet hl hell hG.2.2.1 hG.1 hg e hG.2.1
    obtain ⟨a,ha,hbdy⟩ := boundary_bound hg
    have hbnd := Perron.amplitude e hl hell hG.1 hc hs htest
      (fun z hz ↦ by rw [← hb z hz]; exact hbdy z hz)
    refine ⟨v,hc,hb,?_⟩
    intro x hx
    let s := (1-‖x‖)/2
    have hspos : 0 < s := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx))
    have hin : ∀ z ∈ ball x s, ball z s ⊆ ball (0:V) 1 := by
      intro z hz y hy
      rw [mem_ball] at hz hy ⊢
      dsimp [s] at hz hy
      linarith [dist_triangle y z x, dist_triangle y x (0:V), dist_zero_right x]
    have hb' := fun z hz y hy ↦ hbnd y (ball_subset_closedBall (hin z hz hy))
    have hjet := hjets (ball x s) v s a isOpen_ball hspos ha hb'
      (fun z hz ↦ local_approximants e hl hτ ht hν hf hG (hc.mono ball_subset_closedBall)
        hs htest ha' hspos ha (hin z hz) (hb' z hz))
    have hreg := (hjet.1 x (mem_ball_self hspos)).1
    exact ⟨hreg,equation_at hs htest hx hreg⟩
  · intro G hG v hv hclass
    obtain ⟨hc,hs,htest⟩ := viscosity_of_classical hl hG hclass
    have ha' : SmoothApprox e G v := by
      intro K hin _ ε hε
      refine ⟨v,fun y hy ↦ ⟨(hclass y (hin hy)).1, (hclass y (hin hy)).2.ge,?_⟩⟩
      simpa using hε
    have hp : (0:ℝ) < 1/2 := by norm_num
    have hin : ∀ z ∈ ball (0:V) (1/2), ball z (1/2) ⊆ ball (0:V) 1 := by
      intro z hz y hy
      rw [mem_ball] at hz hy ⊢
      linarith [dist_triangle y z (0:V)]
    have hb' := fun z hz y hy ↦ hv y (ball_subset_closedBall (hin z hz hy))
    have hjet := hjets (ball 0 (1/2)) v (1/2) 1 isOpen_ball hp one_pos hb'
      (fun z hz ↦ local_approximants e hl hτ ht hν hf hG hc hs htest ha' hp one_pos (hin z hz) (hb' z hz))
    refine ⟨(hjet.1 0 (mem_ball_self hp)).2.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    intro y hy
    have h := hjet.2 y hy 0 (mem_ball_self hp)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by positivity))

end Smooth

end MAKH.Perron
