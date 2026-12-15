module
public import DiniEndpoint.ABDiskEntries
/-! The quadratic form of a genuine contact. Only the horizontal bound remains. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {u v w o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B μ β ρ t L U Q : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

variable {x : M} {X z : TangentSpace 𝓘(ℝ,E) x} {m : ℝ} {hw : IsPositiveForm J ωg}
open OrbitCenter

variable {R₁ R₂ Z δ : ℝ} {e : Frame (I:=𝓘(ℝ,E)) x}
  {s : TangentSpace 𝓘(ℝ,E) x → ℝ}
  {T₀ : TangentSpace 𝓘(ℝ,E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (riemannianExp 𝓘(ℝ,E) M x z)}
  {Y : TangentSpace 𝓘(ℝ,E) x}

variable {S W c D₀ r : ℝ}

theorem JetBound.normalized (hv : JetBound E o v P K C D G t μ)
    (hK : 0 < K) (hG : 0 < G) (hX : ‖X‖ = 1) :
    hessian I₀ v x X X / K ≤ G := by
  have hh := (hessianSup_le_iff hv.smooth (mul_nonneg hG.le hK.le)).mp hv.hess x X X
  rw [hX,mul_one,mul_one] at hh
  exact (div_le_iff₀ hK).mpr ((le_abs_self _).trans hh)

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem JetBound.weight_bound (hv : JetBound E o v P K C D G t μ)
    (hP : 0 < P) (hA : 0 ≤ A) (hk : κ ∈ Icc 0 1) (x : M) :
    phase E P κ A C v x ≤ 4+Real.exp (2*A*C) := by
  unfold phase
  apply add_le_add
  · rw [div_le_iff₀ hP]
    calc
      _ ≤ 1*(2*√P)^2 := by have hk' := hk.2; have := hv.grad x; gcongr
      _ = _ := by rw [mul_pow,Real.sq_sqrt hP.le]; ring
  · rw [Real.exp_le_exp,show 2*A*C = A*(2*C) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hv.value x)).1]) hA

/-- Horizontal data at a comparison point. The Hessian in this
inequality is the derivative of the same test as in the mixed bound. -/
def Horizontal (p : ℕ) (K P κ A C L t μ β U Z c R₂ : ℝ) (u v w : M → ℝ)
    (x : M) (X z : TangentSpace I₀ x) (e : Frame (I:=I₀) x) : Prop :=
  let m := maximum E p K P κ A C
  let a := fun y => cap p (m v) (phase E P κ A C v y)
  ∃ (s : TangentSpace I₀ x → ℝ) (Y : TangentSpace I₀ x) (b f₀ h₀ : ℝ),
    supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X s ∧
    ‖Y‖ ≤ R₂*‖z‖ ∧ 0 ≤ f₀ ∧ f₀ ≤ b ∧
    h₀ ≤ max (m u-m v) 0 + Z*β - c*b +
      L*(U*μ + (mvfderiv I₀ v x z-mvfderiv I₀ u x z)/t) +
      U*(1/L+√μ)*f₀ + U/L*(b+3*β) ∧
    peakForm (E:=E) (x:=x) K L t β v w a e s z (X,Y) (X,Y) ≤ (U/L)*h₀

theorem ComparisonPoint.contact [NeZero (finrank ℝ E)]
    (h : ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hp : DiskParameters p κ A C B H D G L U Q)
    (hr : 0 < r) (hf : SmoothFrame (I:=I₀) (x:=x) r e)
    (hg : TiltControl (E:=E) x e z T₀ R₁)
    (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂)
    (hm : mixCost R₁ R₂ D G H L A C ≤ Z) (hf' : fibreCost R₁ G H L U ≤ Z)
    (hS : G ≤ S) (hW : 4+Real.exp (2*A*C) ≤ W)
    (hQ : Q ≤ Z) (hZ : 2*L*U ≤ Z)
    (hc : U*(1/L+√μ)+U/L ≤ c)
    (hl : Horizontal (E:=E) p K P κ A C L t μ β U Z c R₂ u v w x X z e) :
    let m := maximum E p K P κ A C
    Nonempty (Contact (E × E) p S W L U Z c (max (m u-m v) 0) (m v) (m w) β) := by
  intro m
  obtain ⟨s,Y,b,f₀,h₀,hs,hY,hf₀,hb,hu,ht⟩ := hl
  have hG := hp.hessian
  have hP : 0 < P := by linarith [h.original.positive]
  have hK := hP.trans_le h.original.order
  have hL : 0 < L := by linarith [hp.large]
  have hU : 0 < U := by linarith [hp.height,hp.power]
  have hβ := h.muPositive.trans_le h.majorant
  let a := fun y => cap p (m v) (phase E P κ A C v y)
  have he := h.entries hp hr hf hs hg h₁ h₂ hY hm hf'
  obtain ⟨_,hsy,hps,_⟩ := h.peak.second h.jets.smooth h.nextJets.smooth
    (cap_smooth h.jets.smooth P κ A C (m v) p) hK h.positive hL hr hf hs
  have hX : ‖T₀ X‖ = 1 := by rw [T₀.norm_map,h.peak.unit]
  refine ⟨{
    μ := μ, t := t, k := K*‖z‖^2/2, a := mvfderiv I₀ v x z, a₀ := mvfderiv I₀ u x z,
    cv := a x, δ := w (riemannianExp I₀ M x z) - w x, F := f₀, B := b, raw := h₀,
    x := hessian I₀ v x X X / K,
    y := hessian I₀ w (riemannianExp I₀ M x z) (T₀ X) (T₀ X) / K,
    q := phase E P κ A C v x, r := phase E P κ A C w (riemannianExp I₀ M x z),
    Q := peakForm (E:=E) (x:=x) K L t β v w a e s z, D := (X,Y), I := (0,X),
    ht := h.positive, hk := by positivity, radius := h.peak.radius,
    hμ := h.majorant, hF := hf₀, hFB := hb, small := hc, lower := h.peak.lower,
    upper := h.peak.upper, lift := hu, symm := hsy, psd := hps, trace := ht,
    mixed := he.1, vertical := he.2,
    hx := (h.jets.normalized hK hG h.peak.unit).trans hS,
    hy := (h.nextJets.normalized hK hG hX).trans hS,
    hq := (h.jets.weight_bound hP hp.amplitude hp.kappa x).trans hW,
    close := h.close.trans (mul_le_mul_of_nonneg_right hQ hβ.le),
    touch := h.peak.touch.trans (mul_le_mul hZ h.majorant h.muPositive.le
      ((show 0 ≤ 2*L*U by positivity).trans hZ)),
    next := (max_attained h.nextJets.smooth p K P κ A C).2.1 _ _ hX
  }⟩

end MAKH.AB.Auxiliary
