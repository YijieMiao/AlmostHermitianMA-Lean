module
public import MAKH.SharpChart

@[expose] public section
noncomputable section
namespace MAKH.Sharp
open Matrix Set Metric MeasureTheory MAKH MAKH.Frozen MAKH.Sharp
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
variable {m : ℕ} {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace Y]
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Combine the Dini comparison iteration and sharp recovery in real
coordinate charts. There is no uniform Hessian bound or modulus in the
hypotheses. H is the supremum of the individual covariant Hessian.
The analytic unit-ball hypotheses are displayed explicitly. -/
theorem exact_chart
    (hpde : ∀ l L : ℝ, 0 < l → l ≤ L → DirichletOnUnit (EuclideanSpace.basisFun d ℝ) l L ∧
      ∃ D ν : ℝ, 0 ≤ D ∧ 0 < ν ∧ EKOnUnit (EuclideanSpace.basisFun d ℝ) l L D ν)
    (S : X → Set V) (j : X) (p : V) {R : ℝ} (hR : 0 < R) (hp : closedBall p R ⊆ S j)
    {c T C η s L K M N₀ A₀ E₀ : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hC : 0 < C) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hr : 2*R < s) (hL : 0 < L)
    (hK : 0 ≤ K) (hM : 0 < M) (hN : 0 ≤ N₀) (hA₀ : 0 ≤ A₀) (hE₀ : 0 ≤ E₀)
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1) (B U : ℝ≥0) :
    ∃ D : ℝ≥0,
    ∀ (u : X → V → ℝ) (F : Y → ℝ) (ψ : X → V → Y) (G : X → V → ℝ) (b : ℝ)
      (E : X → V → Matrix ι ι ℂ) (W : X → V → Matrix d ι ℂ)
      (Γ : X → V → V →L[ℝ] V →L[ℝ] V) (Q : X → V → V →L[ℝ] V),
    let H := sSup (chartValues S u Γ Q)
    let A := fun x z => E x z + project (W x z) (N (u x) z)
    BddAbove (chartValues S u Γ Q) →
    HolderWith B α F →
    (∀ x p, p ∈ S x → ‖Q x p‖ ≤ M) →
    (∀ x p, p ∈ S x → ‖Γ x p‖ ≤ N₀) →
    (∀ x p, p ∈ S x → (gram (W x p)).map Complex.ofReal ∈ window d η) →
    (∀ x p, p ∈ S x → |F (ψ x p) + b - G x p| ≤ A₀) →
    (∀ x p, p ∈ S x → ‖E x p - 1‖ ≤ E₀) →
    (∀ x p, p ∈ S x → ContinuousOn (u x) (closedBall p s)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ContDiffAt ℝ 3 (u x) z) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖fderiv ℝ (u x) z‖ ≤ K) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, dist (ψ x z) (ψ x p) ≤ L * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, |G x z - G x p| ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖E x z - E x p‖ ≤ C * (1+H) * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖project (W x z) - project (W x p)‖ ≤ C * dist z p) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, ‖N (u x) z‖ ≤ C * (1+H)) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s,
      (A x z).PosDef ∧ c ≤ (A x z).det.re ∧ (A x z).trace.re ≤ T) →
    (∀ x p, p ∈ S x → ∀ z ∈ ball p s, (A x z).det.re = Real.exp (F (ψ x z) + b - G x z)) →
    (∀ z ∈ closedBall p R, ‖project (W j z)‖ ≤ C) →
    (∀ z ∈ closedBall p R, ∀ v, ‖v‖ ≤ 1 → ∃ w, ‖w‖ ≤ 1 ∧ M • Q j z w = v) →
    (∀ z ∈ closedBall p R, |u j z| ≤ U) →
    HolderOnWith D α (Jet.d2 (u j)) (closedBall p (R/2))
    := by
  let Ω := fun r : ℝ => (B:ℝ) * r ^ (α:ℝ)
  have hm : MonotoneOn Ω (Icc 0 (L*s)) := fun _ hx _ _ hxy =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hxy α.coe_nonneg) B.coe_nonneg
  have hΩ : ∀ t ∈ Ioc 0 (L*s), 0 ≤ Ω t :=
    fun t ht => mul_nonneg B.coe_nonneg (Real.rpow_nonneg ht.1.le _)
  have hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 (L*s)) := by
    simpa only [Ω, Real.rpow_one] using
      (power_dini B.coe_nonneg (mul_pos hL hs) (show 0 < (α:ℝ) from hα) one_pos).1
  have hne : ∃ x z, z ∈ S x := ⟨j,p,hp (mem_closedBall_self hR.le)⟩
  obtain ⟨H₀,hest⟩ := chart_estimates (Y:=Y) (ι:=ι) _ hpde S hne hc hT hC hη hη₁ hs hs₁
    hL le_rfl hK hA₀ hE₀ (M:=M) (N:=N₀) Ω hm hΩ hi
  let H₁ := max H₀ 0
  have h₁ : 0 ≤ H₁ := le_max_right _ _
  let M₁ := M^2 * H₁ + K*N₀
  let C₁ := C * (1+H₁)
  have hcc : C ≤ C₁ := by unfold C₁; nlinarith
  let K₁ := ((B:ℝ) * L ^ (α:ℝ) + C).toNNReal
  obtain ⟨t,ht,hsharp⟩ := exact_ma ι p hR (by linarith) hc hT hη (hC.le.trans hcc)
    hα hα' U M₁.toNNReal K₁
  obtain ⟨ρ,hρ,hscale⟩ := hest j t ht
  obtain ⟨D,hD⟩ := hsharp ρ hρ
  refine ⟨D,?_⟩
  intro u F ψ G b E W Γ Q H A hfin hF hQ hΓ hw hv hE₀' hu hdu hg hψ hG hE hW hmat hA he hpj hiQ hU
  have hcoord (x : X) (z : V) :
      hessian (EuclideanSpace.basisFun d ℝ) (u x) z = N (u x) z := by
    ext i k
    simp [N,hessian]
  have hpair := hscale u F ψ G b E W Γ Q hfin
    (fun y z _ => by simpa [Ω, Real.dist_eq] using hF.dist_le (x:=y) (y:=z))
    hQ hΓ hw hv hE₀' hu (fun x q hq z hz => (hdu x q hq z hz).of_le (by norm_num))
    hg hψ hG hE hW (fun x q hq z hz => by rw [hcoord]; exact hmat x q hq z hz)
    (fun x q hq z hz => by dsimp only; rw [hcoord]; exact hA x q hq z hz)
    (fun x q hq z hz => by dsimp only; rw [hcoord]; exact he x q hq z hz)
  have hH : H ≤ H₁ := hpair.1.trans (le_max_left _ _)
  have hdist (x) (hx : x ∈ closedBall p R) (y) (hy : y ∈ closedBall p R) : x ∈ ball y s :=
    mem_ball.2 (by linarith [dist_triangle_right x y p, mem_closedBall.1 hx, mem_closedBall.1 hy])
  have hpow (x) (hx : x ∈ closedBall p R) (y) (hy : y ∈ closedBall p R) :
      dist x y ≤ dist x y ^ (α:ℝ) := by
    have hd := (mem_ball.1 (hdist x hx y hy)).le.trans hs₁
    rcases (dist_nonneg (x:=x) (y:=y)).eq_or_lt with hd₀|hd₀
    · exact hd₀.ge.trans (Real.rpow_nonneg dist_nonneg _)
    simpa using Real.rpow_le_rpow_of_exponent_ge hd₀ hd
      (show (α:ℝ) ≤ 1 by exact_mod_cast hα'.le)
  refine hD (u j) (fun z => F (ψ j z) + b - G j z) (E j) (W j)
    (fun z hz => hdu j z (hp hz) z (mem_ball_self hs)) hU ?_
    (fun x hx y hy => hpair.2 x (hp hx) y (hp hy)) (fun z hz => hw j z (hp hz))
    (fun z hz => (hpj z hz).trans hcc) ?_ ?_
    (power_log_ratio hα'.le hC.le hL.le (by linarith) hF
      (fun x hx y hy => hG j y (hp hy) x (hdist x hx y hy))
      (fun x hx y hy => hψ j y (hp hy) x (hdist x hx y hy))) ?_
  · intro z hz
    exact (coordinate_bound (hp hz) hM hK hN h₁ hfin hH (hg j z (hp hz) z (mem_ball_self hs))
      (hΓ j z (hp hz)) (hiQ z hz)).trans (Real.le_coe_toNNReal M₁)
  · intro x hx y hy
    exact (hE j y (hp hy) x (hdist x hx y hy)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hH) hC.le)
        (hpow x hx y hy) dist_nonneg (hC.le.trans hcc))
  · intro x hx y hy
    exact (hW j y (hp hy) x (hdist x hx y hy)).trans
      (mul_le_mul hcc (hpow x hx y hy) dist_nonneg (hC.le.trans hcc))
  intro z hz
  obtain ⟨hpos,hdet,htr⟩ := hA j z (hp hz) z (mem_ball_self hs)
  exact ⟨hpos,hdet,htr,he j z (hp hz) z (mem_ball_self hs)⟩

end MAKH.Sharp
