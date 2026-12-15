module
public import DiniEndpoint.ABAUXSegment
/-!
# Continuation across a fixed Hessian threshold

A strict improvement of the weighted score at the barrier propagates
the upper Hessian bound from one resolvent to the next.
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

variable {p : ℕ} {H K P κ A C : ℝ}

theorem below_barrier [NeZero (finrank ℝ E)]
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hp : 0 < p) (hK : 0 < K) (hP : 0 < P)
    (hk : 0 ≤ κ) (hH : 2 ≤ H) (hm : maximum E p K P κ A C u ≤ H-1) :
    topScale E u < 1+H*K := by
  obtain ⟨x,X,hX,he⟩ := (top_attained hu).1
  have hh := upper_from_score (v:=u) hp hK hP hk (by linarith : 1 ≤ H-1)
    (fun y Y hY => ((max_attained hu p K P κ A C).2.1 y Y hY).trans hm) x X
  rw [hX,one_pow,mul_one,he] at hh
  linarith only [hh,hK]

theorem continuation (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (ha : 0 < a) (hb : 0 < b) (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (hg' : ContMDiff I₀ 𝓘(ℝ) ∞ g)
    (hu : LogVolume n hw u (fun x => f x+a*u x))
    (hv : LogVolume n hw v (fun x => g x+b*v x))
    (hp : 0 < p) (hK : 0 < K) (hP : 0 < P) (hk : 0 ≤ κ) (hH : 2 ≤ H)
    (hm : maximum E p K P κ A C u ≤ H-1)
    (hgain : ∀ (s : UnitSeg) (w : M → ℝ),
      LogVolume n hw w (fun x => mix (f x) (g x) s+mix a b s*w x) →
      topScale E w ≤ 1+H*K → maximum E p K P κ A C w ≤ H-1) :
    topScale E v < 1+H*K := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  have hsol (s : UnitSeg) : ∃! w, LogVolume n hw w
      (fun x => mix (f x) (g x) s+mix a b s*w x) :=
    solve hd hn hJ hw hg (mix_pos s ha hb) (((contMDiff_const (c:=1-s.val)).mul hf).add
      ((contMDiff_const (c:=s.val)).mul hg'))
  choose V hV using fun s => (hsol s).exists
  let s₀ : UnitSeg := ⟨0,by simp⟩
  let s₁ : UnitSeg := ⟨1,by simp⟩
  have h₀ : V s₀ = u := (hsol s₀).unique (hV s₀) (by simpa [mix,s₀] using hu)
  have h₁ : V s₁ = v := (hsol s₁).unique (hV s₁) (by simpa [mix,s₁] using hv)
  have hc := segment_continuity hd hn hJ hw hg ha hb hf hg' V hV
  have hbase := below_barrier hu.1 hp hK hP hk hH hm
  by_contra! hhigh
  obtain ⟨s,hs⟩ := intermediate_value_univ₂ (a:=s₀) (b:=s₁)
    hc (continuous_const (y:=1+H*K)) (by rw [h₀]; exact hbase.le) (by rw [h₁]; exact hhigh)
  exact (below_barrier (hV s).1 hp hK hP hk hH (hgain s _ (hV s) hs.le)).ne hs

end MAKH.AB.Auxiliary
