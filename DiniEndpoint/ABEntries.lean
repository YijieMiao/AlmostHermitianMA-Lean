module

public import DiniEndpoint.ABTilt
public import DiniEndpoint.ABManifold

/-! The mixed and vertical errors at a contact, with constants uniform in the centre. -/
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace MAKH.AB
open OrbitCenter Profile

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {u v w q c : M → ℝ} {x : M} {δ ρ K G A : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "V" => TangentSpace I₀ x
variable {F : OrbitCenter.Frame (I:=𝓘(ℝ,E)) x} {X z : TangentSpace 𝓘(ℝ,E) x}

variable {p : ℕ} {t μ β L U d m S W P c₀ C : ℝ}
    {T : TangentSpace 𝓘(ℝ,E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (riemannianExp 𝓘(ℝ,E) M x z)}
    {s : TangentSpace 𝓘(ℝ,E) x → ℝ}

def peakForm (K L t β : ℝ) (v w c : M → ℝ) (F : Frame (I:=I₀) x)
    (s : V → ℝ) (z : V) :=
  negForm K (L/t) (supportedPlane (I:=I₀) (x:=x) v w (penaltyAt L β c) K (L/t) F s) (0,z)

theorem Peak.entries (h : Peak (I:=I₀) p u v w q c K t μ β ρ L U d m x X z)
    (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hw : ContMDiff I₀ 𝓘(ℝ) ∞ w)
    (hc : ContMDiff I₀ 𝓘(ℝ) ∞ c) (hK : 0 < K) (ht : 0 < t) (hL : 0 < L)
    (hδ : 0 < δ) (hf : SmoothFrame (I:=I₀) (x:=x) δ F)
    (hs : supports (I:=I₀) (x:=x) p K v q X s)
    (ha : JetBound (E:=E) w A) (hA : 0 ≤ A)
    (hg : TiltControl (E:=E) x F z T C) (Y : V)
    (h₁ : C*(‖mvfderiv I₀ (v-w) x‖ + A*(‖z‖ + ‖Y‖))/K +
      ‖Y‖ * |penaltyAt L β c x| + ‖z‖ * ‖mvfderiv I₀ c x‖ ≤ P*β)
    (h₂ : C*A*‖z‖/K + penaltyAt L β c x - hessian I₀ v x X X / K ≤ P*β) :
    let Q := peakForm (x:=x) K L t β v w c F s z
    let D := hessian I₀ v x X X / K -
      hessian I₀ w (riemannianExp I₀ M x z) (T X) (T X) / K
    D - P*β ≤ Q (X,Y) (0,X) ∧ Q (0,X) (0,X) ≤ D + P*β := by
  intro Q D
  obtain ⟨_,_,_,hQ⟩ := h.second hv hw hc hK ht hL hδ hf hs
  have hm := hg.2 v w hv hw A hA ha X Y h.unit
  have he := hg.1 X h.unit w hw A hA ha
  let a := base (I:=I₀) (penaltyAt L β c) x
  have hda : fderiv ℝ a 0 X = mvfderiv I₀ c x X := by
    have he' : a = fun y => base (I:=I₀) c x y + L^3*β := rfl
    rw [he',fderiv_add_const,(central_jet hc x X).1]
  have hY : |inner ℝ Y X * penaltyAt L β c x| ≤ ‖Y‖ * |penaltyAt L β c x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [h.unit] using abs_real_inner_le_norm Y X)
      (abs_nonneg _)
  have hz : |inner ℝ z X * fderiv ℝ a 0 X| ≤ ‖z‖ * ‖mvfderiv I₀ c x‖ := by
    rw [hda,abs_mul]
    exact mul_le_mul (by simpa [h.unit] using abs_real_inner_le_norm z X)
      (by rw [← Real.norm_eq_abs]; simpa [h.unit] using (mvfderiv I₀ c x).le_opNorm X) (abs_nonneg _) (norm_nonneg _)
  constructor
  · unfold Q D peakForm
    rw [hQ]
    have h₃ := div_le_div_of_nonneg_right (abs_le.mp hm).1 hK.le
    dsimp [a] at hz
    simp only [neg_div,sub_div] at h₃ ⊢
    linarith only [h₃,h₁,(abs_le.mp hY).1,(abs_le.mp hz).1]
  · unfold Q D peakForm
    rw [hQ]
    simp only [map_zero,zero_apply,zero_sub,real_inner_self_eq_norm_sq,
      h.unit,one_pow,one_mul,mul_zero,add_zero,fiber_jet hw hδ hf]
    have h₃ := div_le_div_of_nonneg_right (abs_le.mp he).1 hK.le
    simp only [sub_div,neg_div] at h₃ ⊢
    linarith only [h₃,h₂]

end MAKH.AB
