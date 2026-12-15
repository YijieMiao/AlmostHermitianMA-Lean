module
public import DiniEndpoint.ABAUXTangent
/-!
# Uniform control under the temporary one-sided Hessian bound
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

def TopEstimate (n : ℕ) (hw : IsPositiveForm J ωg) (H B G : ℝ) : Prop :=
  ∀ (o v F : M → ℝ) (P K C t μ : ℝ), Original E o P K C → LogVolume n hw v F →
    0 < t → 0 < μ → topScale E v ≤ 1+H*K →
    (∀ x, |v x-o x| ≤ (8*B)*t*μ) → (8*B)*t*μ ≤ 1 →
    (2*(8*B)+H)*√(K*t*μ) ≤ √P →
    JetBound E o v P K C (2*(8*B)+H) G t μ

theorem top_estimate (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hH : 2 ≤ H) (hB : 1 ≤ B) :
    ∃ G : ℝ, 0 < G ∧ TopEstimate n hw H B G ∧ JetEstimate n hw H B G := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨R,hR,hb⟩ := top_controls_hessian (n:=n) hJ hw hg
  let G := H+2+2*R
  have ht : TopEstimate n hw H B G := by
    intro o v F P K C t μ ho hv ht hμ hcap hc h1 h2
    have hP := zero_lt_one.trans_le ho.positive
    have hK := hP.trans_le ho.order
    have hhi (y) (X : TangentSpace I₀ y) : hessian I₀ v y X X ≤ H*K*‖X‖^2 := by
      by_cases hx : X = 0
      · simp [hx,hessian_def]
      have hn := norm_ne_zero_iff.mpr hx
      let Y := ‖X‖⁻¹ • X
      have hY : ‖Y‖ = 1 := by simp [Y,norm_smul,hx]
      have hu : hessian I₀ v y X X = hessian I₀ v y Y Y * ‖X‖^2 := by
        conv_lhs =>
          rw [show X = ‖X‖ • Y from (smul_inv_smul₀ hn _).symm]
        rw [hessian_def,hessian_def,map_smul,real_inner_smul_left,real_inner_smul_right]
        ring
      exact hu.trans_le (mul_le_mul_of_nonneg_right
        (by linarith only [(top_attained hv.1).2 y Y hY,hcap]) (sq_nonneg _))
    have hd := interpolate ho.smooth hv.1 hK ht hμ (by linarith : 0 ≤ H) (by positivity : 0 ≤ 8*B)
      (ho.hess.trans (mul_le_mul_of_nonneg_right hH hK.le)) hhi hc
    have hgrad (x) : ‖mvfderiv I₀ v x‖ ≤ 2*√P := by
      have h := norm_sub_norm_le (mvfderiv I₀ v x) (mvfderiv I₀ o x)
      linarith only [h,hd x,h2,ho.gradient x]
    refine ⟨hv.1,?_,hgrad,?_,?_,hd⟩
    · intro x
      have h := abs_sub_le (v x) (o x) 0
      rw [sub_zero,sub_zero] at h
      linarith only [h,hc x,h1,ho.value x]
    · have hs := (show √P ≤ P from Real.sqrt_le_iff.mpr
        ⟨hP.le,by nlinarith only [ho.positive]⟩).trans ho.order
      unfold G
      linarith only [hb v F _ hv (by positivity) hgrad,hcap,ho.size,
        mul_le_mul_of_nonneg_right hs hR]
    · intro x
      exact (hc x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hB,hH]) (by positivity)) hμ.le)
  refine ⟨G,by unfold G; linarith,ht,?_⟩
  intro p o v F P K κ A C t μ ho hv hp hk ht' hμ hm
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  obtain ⟨x,X,hX,he⟩ := (top_attained hv.1).1
  have hh := upper_from_score (v:=v) hp hK hP hk (by linarith : 1 ≤ H)
    (fun y Y hY => ((max_attained hv.1 p K P κ A C).2.1 y Y hY).trans hm) x X
  rw [hX,one_pow,mul_one,he] at hh
  exact ht o v F P K C t μ ho hv ht' hμ (by linarith only [hh])

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem JetBound.phase_upper (hv : JetBound E o v P K C D G t μ) (hP : 0 < P)
    (hk : κ ∈ Icc 0 1) (hA : 0 ≤ A) (x : M) :
    1 ≤ Real.exp (A*(C-v x)) ∧ Real.exp (A*(C-v x)) ≤ Real.exp (2*A*C) ∧
    phase E P κ A C v x ≤ phaseBound A C := by
  have h₀ := abs_le.mp (hv.value x)
  have h₁ := Real.one_le_exp (mul_nonneg hA (sub_nonneg.mpr h₀.2))
  have h₂ : Real.exp (A*(C-v x)) ≤ Real.exp (2*A*C) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₀.1 hA])
  refine ⟨h₁,h₂,add_le_add ?_ h₂⟩
  rw [div_le_iff₀ hP]
  refine (mul_le_of_le_one_left (sq_nonneg _) hk.2).trans ?_
  calc
    _ ≤ (2*√P)^2 := pow_le_pow_left₀ (norm_nonneg (mvfderiv I₀ v x)) (hv.grad x) 2
    _ = 4*P := by rw [mul_pow,Real.sq_sqrt hP.le]; ring

end MAKH.AB.Auxiliary
