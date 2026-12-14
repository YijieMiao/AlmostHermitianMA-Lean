module

public import MAKH.PairedEndpoint

@[expose] public section

/-!
# The chosen horizontal fields

Use the same first-order correction and complex-linear scale field as in
MA §3.2. The variance estimate here has no free test family and no free
endpoint Hessian. The remaining horizontal comparison input is written
in terms of the original quadratic form Q.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {h : ℝ → V} {ρ B m p q r L A C a c ε K G₀ D : ℝ} {u w : V → ℝ}
  {F : V × V → V} {ψ : ℝ → ℝ} {G : V → V} {J : V →L[ℝ] V}
  {d : V →L[ℝ] V →L[ℝ] V}

/-- The specific fields H_X of MA §3.2. Here d = ∇J at the base. -/
def chosen (J : V →L[ℝ] V) (d : V →L[ℝ] V →L[ℝ] V) (ξ : V →L[ℝ] ℝ)
    (p : ℝ) (h : ℝ → V) (X : V) (z : ℝ) := Transport.H J d ξ p (h z) X

theorem chosen_bound {ξ : V →L[ℝ] ℝ} (ho : ∀ X, ‖J X‖ = ‖X‖) (hξ : ‖ξ‖ ≤ a)
    (hp : 1 ≤ p) (hh : ContinuousOn h segment) (hm : (∫ z, h z ∂intervalLaw) = 0)
    (hb : ∀ z ∈ segment, ‖h z‖ ≤ D*r) (X : V) (hX : ‖X‖ = 1) :
    ContinuousOn (chosen J d ξ p h X) segment ∧
    (∫ z, chosen J d ξ p h X z ∂intervalLaw) = 0 ∧
    ∀ z ∈ segment, ‖chosen J d ξ p h X z‖ ≤ ((2*a+‖d‖/2)*D)*r := by
  refine ⟨((Transport.H J d ξ p).flip X).continuous.comp_continuousOn hh,
    (Transport.variations_mean J d ξ p (law_int hh) hm X).2,?_⟩
  intro z hz
  have h₁ : |ξ X| ≤ a := by
    rw [← Real.norm_eq_abs]
    exact (ξ.le_opNorm X).trans (by rwa [hX,mul_one])
  have h₂ : |ξ (J X)| ≤ a := by
    rw [← Real.norm_eq_abs]
    exact (ξ.le_opNorm _).trans (by rwa [ho,hX,mul_one])
  have ha := (norm_nonneg _).trans hξ
  refine (Transport.H_bound ho d ξ hp _ _).trans ?_
  rw [hX,mul_one]
  calc
    _ ≤ (a+a)*(D*r) + ‖d‖*(D*r)/2 := by have := hb z hz;gcongr
    _ = _ := by ring

/-- The input from the horizontal comparison and determinant deficit.
The geometry of this inequality remains separate from the mixed argument. -/
def Horizontal (B r p q L A ε : ℝ) (u w : V → ℝ) (F : V × V → V)
    (h : ℝ → V) (J : V →L[ℝ] V) (d : V →L[ℝ] V →L[ℝ] V) : Prop :=
  let Y := chosen J d (fderiv ℝ w 0) p h
  ∀ X : V, ‖X‖ = 1 →
    Q B r p q L u w (u ∘ F) h X (Y X) +
    Q B r p q L u w (u ∘ F) h (J X) (Y (J X)) ≤ A*L*ε^2

/-- The HS estimate with the actual correction, gradient G and endpoint
coordinate map F. -/
theorem variance_of_horizontal {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (hd : Data m ρ B r p q L u w (u ∘ F) ψ h)
    (hmax : Maximizes m ρ B u w (u ∘ F) ψ h)
    (hn : NormalEndpoint F ρ K) (ho : ∀ X, ‖J X‖ = ‖X‖)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0) (hL : 1 ≤ L) (hε : r ≤ ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hG₀ : 0 ≤ G₀) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hw : ‖fderiv ℝ w 0‖ ≤ a) (hβ : |q+p^2-2*p| ≤ c)
    (hb : ∀ z ∈ segment, ‖h z‖ ≤ D*r)
    (hu : ∀ z ∈ segment, ContDiffAt ℝ 2 u (h z))
    (hdu : ∀ v, ‖v‖ ≤ ρ → HasFDerivAt u (innerSL ℝ (G v)) v)
    (hG : ∀ z ∈ segment, ContDiffAt ℝ 1 G (h z))
    (hgrad : ∀ z ∈ segment, ‖G (h z)‖ ≤ G₀)
    (hop : ∀ z ∈ segment, ‖fderiv ℝ G (h z)‖ ≤ C*L)
    (hcmp : Horizontal B r p q L A ε u w F h J d) :
    √(∫ z, ∑ i, ‖(fderiv ℝ G (h z) - ∫ y, fderiv ℝ G (h y) ∂intervalLaw)
      (e i)‖^2 ∂intervalLaw) ≤
      varianceConstant (Fintype.card ι) A B C ((2*a+‖d‖/2)*D) a c ((C+G₀)*K*D) * L * ε := by
  have hh := hd.2.1
  have hv (z) (hz : z ∈ segment) := (hd.2.2.1 z hz).trans_lt (half_lt_self hd.1)
  have hS := fiber_operator hn hv hd.endpoint hdu (fun z hz => (hG z hz).differentiableAt_one)
  have hcont : ContinuousOn (fun z => fderiv ℝ G (h z)) segment := fun z hz =>
    ((hG z hz).fderiv_right (m := 0) (by simp)).continuousAt.comp_continuousWithinAt (hh z hz)
  exact variance_of_paired e hd hmax hS hcont (zero_le_one.trans hp) hp' hq
    (zero_le_one.trans hL) hε hA hB hC (by positivity) ha hc (by positivity) hop hw hβ J ho
    (chosen J d (fderiv ℝ w 0) p h) (chosen_bound ho hw hp hh hd.2.2.2.1 hb) hcmp
    (fun z hz => endpoint_coordinate_error hn (hv z hz) (hu z hz) hdu
      (hG z hz).differentiableAt_one (hgrad z hz) (hop z hz) hC hK hL (hb z hz))

end MAKH.Paired
