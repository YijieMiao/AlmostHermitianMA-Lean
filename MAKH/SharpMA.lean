module

public import MAKH.SharpLinear

@[expose] public section
open Matrix Set Metric
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
noncomputable section
namespace MAKH.Sharp
open MAKH.Frozen
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "X" => Space (Fin (n+1))

/-- Local exact-exponent recovery for a family of smooth MA solutions.
Only one common scale of small oscillation of D²u is needed. The threshold
is chosen before that scale, both before the solution and the coefficients.
The dimension here is real and can be any positive integer. -/
theorem exact_ma (ι : Type*) [Fintype ι] [DecidableEq ι] (p : X)
    {R c T η C : ℝ} (hr : 0 < R) (hr' : R ≤ 1) (hc : 0 < c) (ht : 0 < T)
    (hη : 0 < η) (hC : 0 ≤ C)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) (U M K : ℝ≥0) :
    ∃ t : ℝ, 0 < t ∧ ∀ ρ : ℝ, 0 < ρ → ∃ D : ℝ≥0,
    ∀ (u f : X → ℝ) (E : X → Matrix ι ι ℂ) (W : X → Matrix I ι ℂ),
      (∀ x ∈ closedBall p R, ContDiffAt ℝ 3 u x) →
      (∀ x ∈ closedBall p R, |u x| ≤ U) →
      (∀ x ∈ closedBall p R, ‖Jet.d2 u x‖ ≤ M) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, dist x y ≤ ρ →
        ‖Jet.d2 u x - Jet.d2 u y‖ < t) →
      (∀ x ∈ closedBall p R, (gram (W x)).map Complex.ofReal ∈ window I η) →
      (∀ x ∈ closedBall p R, ‖project (W x)‖ ≤ C) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R, ‖E x - E y‖ ≤ C * dist x y ^ (α:ℝ)) →
      (∀ x ∈ closedBall p R, ∀ y ∈ closedBall p R,
        ‖project (W x) - project (W y)‖ ≤ C * dist x y ^ (α:ℝ)) →
      HolderOnWith K α f (closedBall p R) →
      (∀ x ∈ closedBall p R, let A := E x + project (W x) (N u x)
        A.PosDef ∧ c ≤ A.det.re ∧ A.trace.re ≤ T ∧ A.det.re = Real.exp (f x)) →
      HolderOnWith D α (Jet.d2 u) (closedBall p (R/2)) := by
  obtain ⟨κ,hκ,hκ₁,hwindow⟩ := uniform_ellipticity (ι:=ι) hc ht
  obtain ⟨b,_,hbound,hmod⟩ := compact_slopes I ι hκ C
  let H := coordCost I * M
  have hh : 0 ≤ H := mul_nonneg (coordCost_nonneg I) M.coe_nonneg
  let L := (K:ℝ) + (Fintype.card ι : ℝ) * κ⁻¹ * (C + C * H)
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨ε,he,hest⟩ := exact_of_planes (b:=b) p hr hr' hα hα' U M
    (mul_pos hκ (half_pos hη)) hl
  obtain ⟨δ,hd,hs⟩ := hmod ε he
  obtain ⟨t,r,ht',hr₀,hsmall⟩ := radius I hα hC hh hd
  refine ⟨t,ht',?_⟩
  intro ρ hρ
  obtain ⟨D,hD⟩ := hest (min r ρ) (lt_min hr₀ hρ)
  refine ⟨D,?_⟩
  intro u f E W hu hU hM hosc hg hp hE hW hf heq
  let A := fun x => E x + project (W x) (N u x)
  have hA (x) (hx : x ∈ closedBall p R) : A x ∈ window ι κ := by
    obtain ⟨h₁,h₂,h₃,_⟩ := heq x hx
    exact hwindow _ h₁ h₂ h₃
  have hn (x) (hx : x ∈ closedBall p R) : ‖N u x‖ ≤ H :=
    (N_le u x).trans (mul_le_mul_of_nonneg_left (hM x hx) (coordCost_nonneg I))
  refine hD u (fun x => slope (A x) (project (W x))) hu hU hM
    (fun x hx => rank_one_lower hκ hκ₁.le _ _ (hA x hx) (hg x hx))
    (fun x hx => hbound _ (hA x hx) _ (hp x hx)) ?_
    (ma_plane hκ hκ₁.le u E W hf hn hA (fun x hx => ?_) hE hW)
  · intro x hx y hy hxy
    obtain ⟨hrx,hry⟩ := le_min_iff.mp hxy
    obtain ⟨h₁,h₂⟩ := hsmall _ dist_nonneg hrx
    exact hs _ (hA x hx) _ (hA y hy) _ _ (hp x hx) (hp y hy)
      ((matrix_diff (hp x hx) (hn y hy) (hE x hx y hy) (hW x hx y hy)).trans_lt
        (h₂ _ (hosc x hx y hy hry))) ((hW x hx y hy).trans_lt h₁)
  · rw [(heq x hx).2.2.2, Real.log_exp]

end MAKH.Sharp
