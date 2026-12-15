module
public import DiniEndpoint.ABAUXFirstScale
/-!
# Reduction from dyadic steps to an active maximum along one segment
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

structure Preceding (n : ℕ) (hw : IsPositiveForm J ωg)
    (o u : M → ℝ) (p : ℕ) (P K κ A C H B t μ : ℝ) : Prop where
  volume : ∃ g, LogVolume n hw u g
  close : ∀ x, |u x-o x| ≤ 2*B*t*μ
  bound : maximum E p K P κ A C u ≤ H-1

/-- Local maximum inequality along a scale segment. Only the upper
Hessian of the current solution has been bounded at this stage. -/
def PathDecrease (n : ℕ) (hw : IsPositiveForm J ωg)
    (p : ℕ) (κ A C H B c₁ C₁ δ : ℝ) : Prop :=
  ∀ (o F u w v f : M → ℝ) (P K t r μ β : ℝ) (s : UnitSeg),
    Original E o P K C → LogVolume n hw o F → P/K ≤ δ →
    0 < t → t ≤ 1 → r ∈ Icc (t/2) t →
    0 < μ → β = μ+(t*μ/(P/K))^(1/3:ℝ) → β ≤ δ →
    ScaleData E F f (2*B) t μ →
    Preceding n hw o u p P K κ A C H B t μ →
    Preceding n hw o w p P K κ A C H B t μ →
    LogVolume n hw v (fun x => f x+(v x-mix (u x) (w x) s)/r) →
    topScale E v ≤ 1+H*K →
    let m := maximum E p K P κ A C
    1/4 < m v → m v+c₁*(r/(P/K)) ≤ mix (m u) (m w) s+C₁*β

theorem path_step (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hdrop : PathDecrease n hw p κ A C H B c₁ C₁ δ)
    (hp : 0 < p) (hk : 0 ≤ κ) (hH : 2 ≤ H) (hc : 0 < c₁)
    (ho : Original E o P K C) (hi : LogVolume n hw o F) (hδ : P/K ≤ δ)
    (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ 2*a) (ht' : t ≤ 1)
    (hμ : 0 < μ) (hβ : β = μ+(t*μ/(P/K))^(1/3:ℝ)) (hβ' : β ≤ δ)
    (hf : ScaleData E F f (2*B) t μ) (hg' : ScaleData E F g (2*B) t μ)
    (hu : Preceding n hw o u p P K κ A C H B t μ)
    (hw' : Preceding n hw o w p P K κ A C H B t μ)
    (h₀ : LogVolume n hw w (fun x => f x+(w x-u x)/a))
    (h₁ : LogVolume n hw v (fun x => g x+(v x-w x)/t))
    (hcap : max (maximum E p K P κ A C u) (maximum E p K P κ A C w)+C₁*β ≤ H-1) :
    1/4 < maximum E p K P κ A C v →
    maximum E p K P κ A C v+c₁*(t/(P/K)) ≤ maximum E p K P κ A C w+C₁*β := by
  let f₀ := fun x => f x-u x/a
  let f₁ := fun x => g x-w x/t
  obtain ⟨_,hu'⟩ := hu.volume
  have smooth₀ : ContMDiff I₀ 𝓘(ℝ) ∞ f₀ :=
    hf.smooth.sub (hu'.1.div_const a)
  have smooth₁ : ContMDiff I₀ 𝓘(ℝ) ∞ f₁ :=
    hg'.smooth.sub (h₀.1.div_const t)
  have he₀ : LogVolume n hw w (fun x => f₀ x+a⁻¹*w x) := by
    convert h₀ using 1
    funext x
    unfold f₀
    ring
  have he₁ : LogVolume n hw v (fun x => f₁ x+t⁻¹*v x) := by
    convert h₁ using 1
    funext x
    unfold f₁
    ring
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  have hpos := ha.trans_le hat
  have htop : topScale E v < 1+H*K := by
    refine continuation hd hn hJ hg (inv_pos.mpr ha) (inv_pos.mpr hpos)
      smooth₀ smooth₁ he₀ he₁ hp hK hP hk hH hw'.bound ?_
    intro s W hwS htop
    rcases le_or_gt (maximum E p K P κ A C W) (1/4) with hlo|hhi
    · linarith only [hlo,hH]
    obtain ⟨r,θ,hr,he⟩ := inverse_path ha hat ht s
    have hW : LogVolume n hw W (fun x =>
        mix (f x) (g x) s + (W x-mix (u x) (w x) θ)/r) := by
      convert hwS using 1
      exact funext fun x => (he _ _ _ _ _).symm
    have hh := hdrop o F u w W _ P K t r μ β θ ho hi hδ hpos ht' hr hμ hβ hβ'
      (hf.interp hg' hpos s) hu hw' hW htop hhi
    refine (le_add_of_nonneg_right (mul_nonneg hc.le
      (div_nonneg ((half_pos hpos).le.trans hr.1) (div_pos hP hK).le))).trans
        (hh.trans ((add_le_add (mix_le θ (le_max_left _ _) (le_max_right _ _)) le_rfl).trans hcap))
  let s : UnitSeg := ⟨1,by simp⟩
  have hV : LogVolume n hw v (fun x => g x+(v x-mix (u x) (w x) s)/t) := by
    simpa [s,mix] using h₁
  simpa [s,mix] using hdrop o F u w v g P K t t μ β s ho hi hδ hpos ht'
    ⟨half_le_self hpos.le,le_rfl⟩ hμ hβ hβ' hg' hu hw' hV htop.le

end MAKH.AB.Auxiliary
