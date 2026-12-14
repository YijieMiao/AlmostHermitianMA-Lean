module

public import MAKH.PairedDrift

@[expose] public section

/-!
# Drift sign and absorption in the Hermitian comparison

MA §3.2, ending at (3.12). This separates the scalar absorption from
the geometric remainder estimates. The latter still need uniform
bounds for the actual normal neighborhoods of the manifold.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {h : ℝ → E} {ρ B m p q r L K b l : ℝ} {u : E → ℝ}
  {F : E × E → E} {ψ Φ : ℝ → ℝ} {J : E →L[ℝ] E} {d : E →L[ℝ] E →L[ℝ] E}

/-- Log-weight derivatives evaluated using w=Φ∘u, Φ'=l and Φ''=−bl. -/
theorem weight_chain (hu : ContDiffAt ℝ 2 u 0) (hΦ : ContDiffAt ℝ 2 Φ (u 0))
    (hl : deriv Φ (u 0) = l) (hb : deriv (deriv Φ) (u 0) = -b*l) (X : E) :
    fderiv ℝ (Φ ∘ u) 0 X = l*fderiv ℝ u 0 X ∧
    fderiv ℝ (fderiv ℝ (Φ ∘ u)) 0 X X =
      l*fderiv ℝ (fderiv ℝ u) 0 X X - b*l*(fderiv ℝ u 0 X)^2 := by
  obtain ⟨hc,h₁,h₂⟩ := along_derivatives hu X
  obtain ⟨_,h₃,h₄⟩ := along_derivatives (hΦ.comp 0 hu) X
  have he : along u X 0 = u 0 := by simp [along]
  have hφ : ContDiffAt ℝ 2 Φ (along u X 0) := he.symm ▸ hΦ
  have hd := (hc.differentiableAt (by simp)).hasDerivAt
  have h' := ((hφ.differentiableAt (by simp)).hasDerivAt.comp 0 hd).deriv
  have hw : deriv (along (Φ ∘ u) X) =ᶠ[𝓝 0] (deriv Φ ∘ along u X) * deriv (along u X) := by
    filter_upwards [hc.eventually (by simp),
      hc.continuousAt.tendsto.eventually (hφ.eventually (by simp))] with t ht hs
    exact ((hs.differentiableAt (by simp)).hasDerivAt.comp t
      (ht.differentiableAt (by simp)).hasDerivAt).deriv
  have hm := ((Moving.derivative_differentiable hφ).hasDerivAt.comp 0 hd).mul
    (Moving.derivative_differentiable hc).hasDerivAt
  rw [← h₃,← h₄,hw.deriv_eq,hm.deriv]
  constructor
  · rw [he,hl,h₁] at h'
    exact h'
  · simp only [Function.comp_apply,he,h₁,h₂,hb,hl]
    ring

/-- The drift vector may be arbitrary. The sign of ξ(Y) is positive.
The Hessian relation is the real projection at the center for a unit X. -/
theorem center_cancel (hu : ContDiffAt ℝ 2 u 0) (hΦ : ContDiffAt ℝ 2 Φ (u 0))
    (hl : deriv Φ (u 0) = l) (hb : deriv (deriv Φ) (u 0) = -b*l)
    (X Y : E) {A : ℝ}
    (hproj : fderiv ℝ (fderiv ℝ u) 0 X X + fderiv ℝ (fderiv ℝ u) 0 (J X) (J X) =
      2*(A-1) - fderiv ℝ u 0 Y) :
    fderiv ℝ (fderiv ℝ (Φ ∘ u)) 0 X X + fderiv ℝ (fderiv ℝ (Φ ∘ u)) 0 (J X) (J X) +
      fderiv ℝ (Φ ∘ u) 0 Y =
      2*l*(A-1) - b*l*((fderiv ℝ u 0 X)^2+(fderiv ℝ u 0 (J X))^2) := by
  rw [(weight_chain hu hΦ hl hb X).2,(weight_chain hu hΦ hl hb (J X)).2,
    (weight_chain hu hΦ hl hb Y).1]
  linear_combination l * hproj

/-- A quantitative Young inequality. Here l=Φ' is positive. It suffices
to choose b ≥ 2C², then l ≥ 2(C+1), and to take the scale small enough
that the term C(r+1/L)d² is at most one. -/
theorem absorb_errors {C t x y : ℝ}
    (hl : 2*(C+1) ≤ l) (hC : 0 ≤ C) (hb : 2*C^2 ≤ b)
    (hs : C*t*(|l*x|+|l*y|)^2 ≤ 1) :
    -2*l - b*l*(x^2+y^2) + C*(1+(|l*x|+|l*y|)+t*(|l*x|+|l*y|)^2) ≤ 0 := by
  have hl₀ : 0 ≤ l := by linarith
  have ha (z : ℝ) : C*|l*z| ≤ b*l*z^2/2 + l/4 := by
    rw [abs_mul,abs_of_nonneg hl₀]
    have hm := mul_le_mul_of_nonneg_right hb (sq_nonneg z)
    have hq : C*|z| ≤ b*z^2/2 + 1/4 := by
      have hv := sq_nonneg (C*|z| - 1/2)
      rw [sub_sq,mul_pow,sq_abs] at hv
      linarith only [hm,hv]
    linarith only [mul_le_mul_of_nonneg_left hq hl₀]
  have hp := mul_nonneg (mul_nonneg ((by positivity : 0 ≤ 2*C^2).trans hb) hl₀)
    (add_nonneg (sq_nonneg x) (sq_nonneg y))
  linarith only [hl,ha x,ha y,hp,hs,hl₀]


variable [CompleteSpace E]

/-- The comparison before determinant estimates. Parameters A,N are the
central and averaged Hermitian evaluations in a unit direction. Parameter
g is the averaged background norm squared. The lower endpoint bound
covers the replacement of velocities and the acceleration. It involves
only the endpoint integrals and is independent of the normalized weight
Hessian. The last hypothesis is a scalar budget for the remainders. -/
theorem compare_of_errors
    (hd : Data m ρ B r p q L u (Φ ∘ u) (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u (Φ ∘ u) (u ∘ F) ψ h)
    (hn : NormalEndpoint F ρ K) (hu : ∀ z ∈ segment, ContDiffAt ℝ 2 u (h z))
    (hΦ : ContDiffAt ℝ 2 Φ (u 0)) (hl : deriv Φ (u 0) = l)
    (hb : deriv (deriv Φ) (u 0) = -b*l)
    (ho : ∀ X, ‖J X‖ = ‖X‖) (hsk : ∀ X, ⟪X,J X⟫ = 0) (hj : ∀ X, J (J X) = -X)
    (X Y : E) (hX : ‖X‖ = 1) {A N g c C D α β δ err : ℝ}
    (hproj : fderiv ℝ (fderiv ℝ u) 0 X X + fderiv ℝ (fderiv ℝ u) 0 (J X) (J X) =
      2*(A-1) - fderiv ℝ u 0 Y)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0)
    (hc : |q+p^2-2*p| ≤ c) (hD : 0 ≤ D) (hsize : ∀ z ∈ segment, ‖h z‖ ≤ D*r)
    (W : ℝ → E) (hw : ContinuousOn W segment) (T : E →L[ℝ] E)
    (hδ : 0 ≤ δ)
    (h₁ : ∀ z ∈ segment, ‖W z - fderiv ℝ F (0,h z) (Y,0) - T (h z)‖ ≤ α)
    (h₂ : ∀ z ∈ segment, ‖W z - fderiv ℝ F (0,h z) (Y,0)‖ ≤ β)
    (h₃ : ∀ z ∈ segment, ‖fderiv ℝ u (h z) - fderiv ℝ u 0‖ ≤ δ)
    (hC : 0 ≤ C) (hl' : 2*(C+1) ≤ l) (hb' : 2*C^2 ≤ b) :
    let ξ := fderiv ℝ (Φ ∘ u) 0
    let t := |ξ X|+|ξ (J X)|
    let k := correctionSize B D d
    let H := chosen J d ξ p h
    let P := fun U => ∫ z, endpointB (u ∘ F) h U (H U) z ∂intervalLaw
    2*(N-g) - (∫ z, fderiv ℝ u (h z) (W z) ∂intervalLaw) - err ≤ P X + P (J X) →
    L*r^2*(4*(4+c)*t*k + 2*(2+c)*k^2) + 2*(g-1) + err + (‖fderiv ℝ u 0‖*α + δ*β) ≤
      L*r^2 * (C*(1+t+(r+L⁻¹)*t^2)) →
    C*(r+L⁻¹)*t^2 ≤ 1 →
    pairedQ B r p q L u (Φ ∘ u) F h J d X ≤ 2*((1+l*(L*r^2))*A-N) := by
  intro ξ t k H P hgeo hbudget hsmall
  have hu₀ := hd.2.2.2.2.2.2.2.1
  have hcost := chosen_cancel (d := d) hd.2.1 hB hd.2.2.2.2.1 hd.2.2.2.2.2.1 hp hp'
    hq hc hD hsize ho hsk hj ξ X hX
  have hcancel := center_cancel hu₀ hΦ hl hb X Y hproj
  have hrem := (abs_le.mp (drift_remainder hd hmax hn hu Y W hw T hδ h₁ h₂ h₃)).2
  have ht : t = |l*fderiv ℝ u 0 X| + |l*fderiv ℝ u 0 (J X)| := by
    unfold t ξ
    rw [(weight_chain hu₀ hΦ hl hb X).1,(weight_chain hu₀ hΦ hl hb (J X)).1]
  rw [ht] at hsmall
  have ha := absorb_errors hl' hC hb' hsmall
  rw [← ht] at ha
  have hpos : 0 ≤ L*r^2 := by positivity
  let D₀ := L*r^2
  let s := (fderiv ℝ u 0 X)^2+(fderiv ℝ u 0 (J X))^2
  have hstep : pairedQ B r p q L u (Φ ∘ u) F h J d X ≤
      2*((1+l*D₀)*A-N) + D₀*(-2*l-b*l*s+C*(1+t+(r+L⁻¹)*t^2)) := by
    unfold pairedQ Q
    dsimp only
    dsimp only at hcost
    unfold P H at hgeo
    unfold D₀ s
    unfold k at hbudget
    unfold t at hbudget ⊢
    unfold ξ at hbudget hgeo hcost ⊢
    linear_combination hproj + L*r^2*hcancel + L*r^2*hcost + hgeo + hbudget + hrem
  exact hstep.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos ha))

end MAKH.Paired
