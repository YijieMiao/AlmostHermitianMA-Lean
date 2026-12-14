module

public import MAKH.PerronInterpolate

@[expose] public section

noncomputable section

namespace MAKH.Perron

open MAKH.Frozen Metric Filter Set Topology Matrix
open scoped RealInnerProductSpace

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Matrix d d ℝ → ℝ} {u v q : V → ℝ} {x : V} {l L ν τ : ℝ}

namespace Oscillation

variable {δ : ℝ} {f : V → ℝ}


/-- A bound on variation with respect to the centre. The difference
is not divided by the squared step and all steps up to τ are included. -/
def Variation (u : V → ℝ) (τ δ : ℝ) :=
  ∀ x y h : V, ‖x‖ ≤ 2*τ → ‖y‖ ≤ 2*τ → ‖h‖ ≤ τ →
    |diff u x h - diff u y h| ≤ δ

def oddAt (u : V → ℝ) (x y : V) := (u (x+y) - u (x-y))/2

def bipolar (u : V → ℝ) (x y : V) := (oddAt u x y - oddAt u (-x) y)/2

omit [InnerProductSpace ℝ V] in
theorem bipolar_symm (u : V → ℝ) (x y : V) : bipolar u x y = bipolar u y x := by
  unfold bipolar oddAt
  rw [add_comm x y,show -x+y = y-x by abel, show -y+x = x-y by abel,
    show -x-y = -y-x by abel]
  ring

omit [InnerProductSpace ℝ V] in
theorem Variation.odd (hu : Variation u τ δ) (hδ : 0 ≤ δ)
    (hc : ContinuousOn u (ball 0 1)) (ht : τ < 1/4) (hx : ‖x‖ ≤ τ) :
    AlmostLinear (oddAt u x) τ δ := by
  refine ⟨fun y ↦ ?_,?_,?_⟩
  · simp only [oddAt,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  · have h₁ : MapsTo (fun y ↦ x+y) (closedBall (0:V) τ) (ball 0 1) := by
      intro y hy
      rw [mem_ball,dist_zero_right]
      linarith only [norm_add_le x y,mem_closedBall_zero_iff.mp hy,hx,ht]
    have h₂ : MapsTo (fun y ↦ x-y) (closedBall (0:V) τ) (ball 0 1) := by
      intro y hy
      rw [mem_ball,dist_zero_right]
      linarith only [norm_sub_le x y,mem_closedBall_zero_iff.mp hy,hx,ht]
    exact ((hc.comp (continuous_const.add continuous_id).continuousOn h₁).sub
      (hc.comp (continuous_const.sub continuous_id).continuousOn h₂)).div_const _
  · intro y h hy hh
    have hi := hu (x+y) (x-y) h (by linarith [norm_add_le x y]) (by linarith [norm_sub_le x y]) hh
    have he : diff (oddAt u x) y h = (diff u (x+y) h - diff u (x-y) h)/2 := by
      unfold diff oddAt
      rw [← add_assoc x y h, ← add_sub_assoc,← sub_sub,
        show x-(y-h) = x-y+h by abel]
      ring
    rw [he,abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [hi,hδ]

omit [InnerProductSpace ℝ V] in
theorem Variation.bilinear_slice (hu : Variation u τ δ) (hδ : 0 ≤ δ)
    (hc : ContinuousOn u (ball 0 1)) (ht : τ < 1/4) (hx : ‖x‖ ≤ τ) :
    AlmostLinear (bipolar u x) τ δ := by
  have h₁ := hu.odd hδ hc ht hx
  have h₂ := hu.odd hδ hc ht (show ‖-x‖ ≤ τ by simpa using hx)
  refine ⟨fun y ↦ ?_,(h₁.2.1.sub h₂.2.1).div_const _,?_⟩
  · rw [bipolar,bipolar,h₁.1,h₂.1]; ring
  · intro y h hy hh
    have h3 := abs_le.mp (h₁.2.2 y h hy hh)
    have h4 := abs_le.mp (h₂.2.2 y h hy hh)
    unfold diff at *
    unfold bipolar
    exact abs_le.mpr (by constructor <;> linarith only [h3,h4])

omit [InnerProductSpace ℝ V] in
theorem Variation.diagonal (hu : Variation u τ δ) (hx : ‖x‖ ≤ τ) :
    |u x - (u 0 + oddAt u 0 x + bipolar u x x / 2)| ≤ δ / 4 := by
  have h0 : ‖(0:V)‖ ≤ 2*τ := by rw [norm_zero]; linarith [norm_nonneg x]
  have h1 := abs_le.mp (hu x 0 x (by linarith [norm_nonneg x]) h0 hx)
  have h2 := abs_le.mp (hu (-x) 0 x (by rw [norm_neg]; linarith [norm_nonneg x]) h0 hx)
  simp only [diff,bipolar,oddAt,zero_add,zero_sub,neg_add_cancel,sub_self] at h1 h2 ⊢
  exact abs_le.mpr (by constructor <;> linarith only [h1,h2])

variable [Fintype d]

/-- Tensor product of the one-dimensional interpolants, applied to the
mixed second difference. Symmetry will only be needed on the diagonal. -/
def biInterp (e : OrthonormalBasis d ℝ V) (τ : ℝ) (u : V → ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ i, (τ⁻¹ • innerSL ℝ (e i)).smulRight (interp e τ (bipolar u (τ • e i)))

theorem biInterp_apply (e : OrthonormalBasis d ℝ V) (τ : ℝ) (u : V → ℝ) (x y : V) :
    biInterp e τ u x y = ∑ i, (⟪e i,x⟫ / τ) * interp e τ (bipolar u (τ • e i)) y := by
  rw [biInterp,_root_.sum_apply,_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (τ⁻¹ * ⟪e i,x⟫) * interp e τ (bipolar u (τ • e i)) y = _
  ring

theorem Variation.interp_diagonal (e : OrthonormalBasis d ℝ V) (hu : Variation u τ δ)
    (hτ : 0 < τ) (ht : τ < 1/4) (hδ : 0 ≤ δ)
    (hc : ContinuousOn u (ball 0 1)) (hx : ‖x‖ ≤ τ) :
    |bipolar u x x - biInterp e τ u x x| ≤
      3 * Fintype.card d * δ + Fintype.card d * (3 * Fintype.card d * δ) := by
  have h₁ := (hu.bilinear_slice hδ hc ht hx).approx e hτ hx
  apply (abs_sub_le _ (interp e τ (bipolar u x) x) _).trans
  refine add_le_add h₁ ?_
  rw [interp_apply,biInterp_apply,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply (Finset.sum_le_card_nsmul _ _ _ ?_).trans
  · rw [Finset.card_univ,nsmul_eq_mul]
  · intro i _
    rw [← mul_sub,abs_mul,bipolar_symm u x]
    exact (mul_le_of_le_one_left (abs_nonneg _) (coord_bound e hτ hx i)).trans
      ((hu.bilinear_slice hδ hc ht (axis_bound e hτ i)).approx e hτ hx)

/-- Uniform dimension-dependent error, independent of radius, operator and solution. -/
def factor (n : ℕ) : ℝ := 1 + 5*n + 2*n^2

theorem Variation.quadratic (e : OrthonormalBasis d ℝ V) (hu : Variation u τ δ)
    (hτ : 0 < τ) (ht : τ < 1/4) (hδ : 0 ≤ δ) (hc : ContinuousOn u (ball 0 1)) :
    ∃ (M : V →L[ℝ] ℝ) (A : V →L[ℝ] V →L[ℝ] ℝ),
      (∀ v w, A v w = A w v) ∧ ∀ y ∈ closedBall (0:V) τ,
        |u y - Jet.poly 0 (u 0) M A y| ≤ factor (Fintype.card d) * δ := by
  let B := biInterp e τ u
  let M := interp e τ (oddAt u 0)
  let A := (1/2:ℝ) • (B + B.flip)
  refine ⟨M,A,?_,?_⟩
  · intro v w
    change 1/2 * (B v w + B w v) = 1/2 * (B w v + B v w)
    rw [add_comm]
  intro y hy
  have h := mem_closedBall_zero_iff.mp hy
  have h₀ := abs_le.mp (hu.diagonal h)
  have h₁ := abs_le.mp ((hu.odd hδ hc ht (by simpa using hτ.le : ‖(0:V)‖ ≤ τ)).approx e hτ h)
  have h₂ := abs_le.mp (hu.interp_diagonal e hτ ht hδ hc h)
  have he : A y y = B y y := by
    change 1/2 * (B y y + B y y) = B y y
    ring
  rw [Jet.poly,sub_zero,he]
  unfold B M factor
  have ha : 0 ≤ (Fintype.card d : ℝ) * δ := by positivity
  have hb : 0 ≤ (Fintype.card d : ℝ)^2 * δ := by positivity
  exact abs_le.mpr (by constructor <;> linarith only [h₀,h₁,h₂,hδ,ha,hb])

/-- One fixed-radius oscillation target, with no differentiability or
polynomial approximation in its formulation. -/
def SmallOscillation (e : OrthonormalBasis d ℝ V) (l L τ ν : ℝ) : Prop :=
  ∀ G : Matrix d d ℝ → ℝ, Frozen.UnitOperator l L G →
  ∀ u : V → ℝ, ContinuousOn u (ball 0 1) →
    IsSubsolution e G u → IsSupersolution e G u → SmoothApprox e G u →
    (∀ y ∈ ball (0:V) 1, |u y| ≤ 1) →
    Variation u τ (τ^ν / 4 * τ^2 / factor (Fintype.card d))

theorem flatness (e : OrthonormalBasis d ℝ V)
    (hτ : 0 < τ) (ht : τ < 1/4) (h : SmallOscillation e l L τ ν) :
    Smooth.Flatness e l L τ ν := by
  intro G hG u hc hs ht' ha hb
  have hp : 0 < factor (Fintype.card d) := by unfold factor; positivity
  obtain ⟨M,A,hA,hpoly⟩ := (h G hG u hc hs ht' ha hb).quadratic e hτ ht (by positivity) hc
  refine ⟨u 0,M,A,hA,?_⟩
  simpa only [mul_div_cancel₀ _ hp.ne'] using hpoly

/-- The classical PDE input in the manuscript follows from oscillation
control for translation differences at a single scale. -/
theorem pde_of_oscillation [FiniteDimensional ℝ V] [DecidableEq d] [Nonempty d]
    (e : OrthonormalBasis d ℝ V) (hl : 0 < l)
    (hτ : 0 < τ) (ht : τ < 1/4) (hν : 0 < ν) (h : SmallOscillation e l L τ ν) :
    ∃ D : ℝ, 0 < D ∧ DirichletOnUnit e l L ∧ EKOnUnit e l L D ν :=
  Smooth.pde_of_flatness e hl hτ ht hν (flatness e hτ ht h)
end Oscillation

end MAKH.Perron
