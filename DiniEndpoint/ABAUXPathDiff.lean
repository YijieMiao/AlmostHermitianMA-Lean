module
public import DiniEndpoint.ABAUXDiskDiff

/-!
# The strict loss at a maximum on a continuation path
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

theorem Regime.path_decrease
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ)
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y) :
    PathDecrease n hw p κ A C H B (coercion κ C₀*ratio A C) (diffCost p A C H B D G) δ := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  intro o F u w v f P K t r μ β s ho hi hδ ht ht' hr hμ hβ hb hf hu hw' hv htop m hactive
  obtain ⟨hp,hk,hA,hD,hc,_⟩ := hrg.bounds
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  have hr₀ := (half_pos ht).trans_le hr.1
  have hB := hrg.regularizer
  obtain ⟨hm,h1,h2,h3⟩ := hrg.scales hP hK ht ht' hμ hβ hb
  have hj (l : M → ℝ) (h : Preceding n hw o l p P K κ A C H B t μ) :
      JetBound E o l P K C D G t μ ∧ topScale E l ≤ 1+H*K := by
    obtain ⟨g,hg'⟩ := h.volume
    have htt := (below_barrier hg'.1 hp hK hP hk.1 hrg.height h.bound).le
    refine ⟨?_,htt⟩
    rw [hrg.jets] at h3 ⊢
    refine hrg.top o l g P K C t μ ho hg' ht hμ htt ?_ h2 h3
    intro y
    exact (h.close y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ht.le) hμ.le)
  obtain ⟨hu',htu⟩ := hj u hu
  obtain ⟨hw'',htw⟩ := hj w hw'
  have hclose (y) : |mix (u y) (w y) s-o y| ≤ 2*B*t*μ := by
    rw [show mix (u y) (w y) s-o y = mix (u y-o y) (w y-o y) s by unfold mix; ring]
    exact mix_abs s (hu.close y) (hw'.close y)
  have hv' : JetBound E o v P K C D G t μ := by
    rw [hrg.jets] at h3 ⊢
    refine hrg.top o v _ P K C t μ ho hv ht hμ htop ?_ h2 h3
    intro y
    refine (one_step hd hJ hr₀ hv hi hf.close hclose y).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hr.2 (by positivity : 0 ≤ 2*B*μ),
      show 0 ≤ B*t*μ by positivity]
  obtain ⟨_,hmax,hh⟩ := max_attained hv.1 p K P κ A C
  obtain ⟨x,X,hX,hscore⟩ := hh hactive
  have hhigh : 1/8 ≤ score p K v (phase E P κ A C v) x X := by
    rw [hscore]
    exact (by norm_num : (1:ℝ)/8 ≤ 1/4).trans hactive.le
  obtain ⟨q,hq⟩ := hrg.geo.gauge v _ hv x
  have hmax' (y : M) (Y : TangentSpace I₀ y) (hY : ‖Y‖ = 1) :
      score p K v (phase E P κ A C v) y Y ≤ score p K v (phase E P κ A C v) x X :=
    (hmax y Y hY).trans_eq hscore.symm
  obtain ⟨a,ha,hineq⟩ := hrg.coercive_at hd hJ hg ho hδ ht ht' hr₀ hr.2 hμ hm h1
    hu' hw'' hv' hf htu htw htop s rfl hX hhigh (hmax' x) q hq
  have hsign := mul_nonpos_of_nonneg_of_nonpos hr₀.le (q.L_nonpos ha hmax')
  have hl := weight_lower (l:=TauCeti.Manifold.hessian I₀ v x X X) hp hK
    (hv'.phase_upper hP hk hA x).2.2 hhigh
  have he : coercion κ C₀*ratio A C*(r/(P/K)) ≤
      r*coercion κ C₀*(q.mass+q.energy (base (I:=I₀) v x)+TauCeti.Manifold.hessian I₀ v x X X/P) := by
    rw [show coercion κ C₀*ratio A C*(r/(P/K)) = r*coercion κ C₀*(ratio A C*K/P)
      by field_simp]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hl hP.le).trans
      (le_add_of_nonneg_left (add_nonneg q.mass_ge_zero (q.energy_ge_zero _)))) (by positivity)
  rw [hscore] at hineq
  unfold m
  linarith only [he,hineq,hsign]

end MAKH.AB.Auxiliary
