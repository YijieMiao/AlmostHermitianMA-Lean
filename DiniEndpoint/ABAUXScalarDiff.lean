module
public import DiniEndpoint.ABAUXRegime

/-!
# The scalar lower bound, with the loss independent of the scale
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

variable {R₀ C₀ B₀ ε₀ r : ℝ} {x : M} {X z : TangentSpace 𝓘(ℝ,E) x}
open OrbitCenter Largest
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000

theorem scalar_diff {l m z Y V d : ℝ}
    (hκ : κ ∈ Icc 0 1) (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hμ : 0 < μ) (hβ : μ ≤ β) (hr : 0 < r) (hl : 1 ≤ l) (hV : 0 ≤ V)
    (hY : 1/8 ≤ Y) (hY' : Y ≤ Real.exp (p*phaseBound A C)*H^p)
    (hprev : Y-m-drift p H (phaseBound A C)*phaseConstant G (2*D) A C*β ≤
      p*Y*(1-z/l))
    (hφ : κ/(8*C₀)*Y*V +
      p*Y*((1-z/l-2*B*μ/l)/r - κ*(2*(gradCost B D*β/r))) ≤ d) :
    r*coercion κ C₀*V + Y-m-diffCost p A C H B D G*β ≤ r*d := by
  have h₀ := hμ.trans_le hβ
  have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hκ₀ := hκ.1
  have hgc : 0 ≤ gradCost B D := by unfold gradCost; positivity
  have hY₀ : 0 ≤ Y := (by norm_num : (0:ℝ) ≤ 1/8).trans hY
  have h₁ : r*coercion κ C₀*V ≤ r*(κ/(8*C₀)*Y*V) := by
    unfold coercion
    linarith only [mul_le_mul_of_nonneg_right hY
      (by positivity : 0 ≤ r*(κ/(8*C₀))*V)]
  have h₂ : 2*B*μ/l+κ*(2*(gradCost B D*β)) ≤ (2*B+2*gradCost B D)*β := by
    have he := (div_le_self (by positivity : 0 ≤ 2*B*μ) hl).trans
      (mul_le_mul_of_nonneg_left hβ (by positivity))
    linarith only [he,mul_le_of_le_one_left
      (by positivity : 0 ≤ 2*(gradCost B D*β)) hκ.2]
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hY₀)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY' hp) (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left hφ hr.le
  rw [show r*(κ/(8*C₀)*Y*V + p*Y*((1-z/l-2*B*μ/l)/r - κ*(2*(gradCost B D*β/r)))) =
    r*(κ/(8*C₀)*Y*V) + p*Y*(1-z/l) - p*Y*(2*B*μ/l+κ*(2*(gradCost B D*β))) by
      field_simp; ring] at h₄
  unfold diffCost
  linarith only [h₁,hprev,h₃,h₄]

theorem compare_prior [NeZero (finrank ℝ E)]
    (hv : JetBound E o v P K C D G t μ)
    (hu : JetBound E o u P K C D G t μ)
    (hP : 0 < P) (hK : P ≤ K) (hG : 0 < G) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hk : κ ∈ Icc 0 1) (ht : t ≤ 1) (hm : μ ≤ β) (hμ : 0 ≤ μ)
    (h₁ : √(K*t*μ) ≤ √P*β) (hH : 2 ≤ H)
    (hprev : topScale E u ≤ 1+H*K)
    (hX : ‖X‖ = 1) (hl : 0 < hessian I₀ v x X X) :
    let Y := score p K v (phase E P κ A C v) x X
    Y-maximum E p K P κ A C u-drift p H (phaseBound A C)*phaseConstant G (2*D) A C*β ≤
      p*Y*(1-hessian I₀ u x X X/hessian I₀ v x X X) := by
  have hK' := hP.trans_le hK
  have he : hessian I₀ u x X X / K ≤ H := (div_le_iff₀ hK').mpr
    (by linarith only [hprev,(top_attained hu.smooth).2 x X hX])
  have hβ := hμ.trans hm
  have hgap := hv.gap hu hP hK hG hD hA hk ht hm hμ (le_refl 0)
    (by rw [mul_zero]; positivity) h₁ (x:=x) (y:=x) (dist_self x).le
  exact previous_weight hl hK' (by linarith) he (hv.phase_upper hP hk hA x).2.2
    hgap ((max_attained hu.smooth p K P κ A C).2.1 x X hX) rfl

end MAKH.AB.Auxiliary
