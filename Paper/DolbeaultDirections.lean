module
public import Geometry.KahlerIdentification

/-! Successive solution of compatible directional equations in holomorphic coordinates. -/
@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff Manifold
namespace MAKH.LocalPotential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p x : E} {j : E →L[ℝ] E} {n : ℕ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

def Dbar (j : E →L[ℝ] E) (v : E) (u : E → ℂ) (x : E) :=
  fderiv ℝ u x v + Complex.I * fderiv ℝ u x (j v)

theorem Dbar_regular {u : E → ℂ} (hu : ContDiffAt ℝ ∞ u x) (v : E) :
    ContDiffAt ℝ ∞ (Dbar j v u) x := by
  have h := hu.fderiv_right (m:=∞) (by simp)
  exact (h.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

theorem Dbar_add {u g : E → ℂ} (hu : ContDiffAt ℝ ∞ u x)
    (hg : ContDiffAt ℝ ∞ g x) (v : E) :
    Dbar j v (u+g) x = Dbar j v u x + Dbar j v g x := by
  have hd := hu.differentiableAt (by simp)
  have he := hg.differentiableAt (by simp)
  simp only [Dbar,fderiv_add hd he,add_apply]
  ring

theorem Dbar_sub {u g : E → ℂ} (hu : ContDiffAt ℝ ∞ u x)
    (hg : ContDiffAt ℝ ∞ g x) (v : E) :
    Dbar j v (u-g) x = Dbar j v u x - Dbar j v g x := by
  have hd := hu.differentiableAt (by simp)
  have he := hg.differentiableAt (by simp)
  simp only [Dbar,fderiv_sub hd he,sub_apply]
  ring

theorem Dbar_swap {u : E → ℂ} (hu : ContDiffAt ℝ ∞ u x) (v w : E) :
    Dbar j w (Dbar j v u) x = Dbar j v (Dbar j w u) x := by
  have hd := (hu.fderiv_right (m:=1) (by simp)).differentiableAt_one
  have hv (V W : E) : fderiv ℝ (Dbar j V u) x W =
      fderiv ℝ (fderiv ℝ u) x W V + Complex.I * fderiv ℝ (fderiv ℝ u) x W (j V) := by
    have hV := hd.hasFDerivAt.clm_apply (hasFDerivAt_const V x)
    have hJ := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (j V) x)
    unfold Dbar
    erw [(hV.add (hJ.const_smul Complex.I)).fderiv]
    simp
  have h := hu.isSymmSndFDerivAt (by simp)
  rw [Dbar,Dbar.eq_def j v (Dbar j w u)]
  rw [hv,hv,hv,hv,h w v,h w (j v),h (j w) v,h (j w) (j v)]
  ring

def SolvesDirection (j : E →L[ℝ] E) (n : ℕ) : Prop :=
  ∀ (v p : E) (g : E → ℂ) (ℓ : E →L[ℝ] ℂ), ℓ v = 1 →
    (∀ w, ℓ (j w) = Complex.I * ℓ w) →
    ∀ (W : Fin n → E) (s : Finset (Fin n)), (∀ i ∈ s, ℓ (W i) = 0) →
    (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ g x ∧ ∀ i ∈ s, Dbar j (W i) g x = 0) →
    ∃ u : E → ℂ, ContDiff ℝ ∞ u ∧ ∀ᶠ x in 𝓝 p, Dbar j v u x = g x ∧
      ∀ i ∈ s, Dbar j (W i) u x = 0

theorem solve_subset (hs : SolvesDirection j n)
    (W : Fin n → E) (L : Fin n → E →L[ℝ] ℂ)
    (hL : ∀ i k, L i (W k) = if i = k then 1 else 0)
    (hj : ∀ i x, L i (j x) = Complex.I * L i x)
    (g : Fin n → E → ℂ)
    (hg : ∀ᶠ x in 𝓝 p, (∀ i, ContDiffAt ℝ ∞ (g i) x) ∧
      ∀ i k, Dbar j (W i) (g k) x = Dbar j (W k) (g i) x)
    (s : Finset (Fin n)) :
    ∃ u : E → ℂ, ContDiff ℝ ∞ u ∧ ∀ᶠ x in 𝓝 p, ∀ i ∈ s, Dbar j (W i) u x = g i x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,contDiff_const,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,he⟩ := ih
    let b := g i - Dbar j (W i) u
    have hb : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ b x ∧ ∀ k ∈ s, Dbar j (W k) b x = 0 := by
      filter_upwards [hg,eventually_eventually_nhds.mpr he] with x hx hne
      have hd := Dbar_regular (j:=j) (hu.contDiffAt (x:=x)) (W i)
      refine ⟨(hx.1 i).sub hd, fun k hk => ?_⟩
      have he' : Dbar j (W k) u =ᶠ[𝓝 x] g k := hne.mono fun y hy => hy k hk
      unfold b
      rw [Dbar_sub (hx.1 i) hd, Dbar_swap hu.contDiffAt, hx.2 k i]
      simp only [Dbar,he'.fderiv_eq,sub_self]
    have hl (k) (hk : k ∈ s) : L i (W k) = 0 := by
      rw [hL,ite_eq_right (show i ≠ k from fun h => hi (h.symm ▸ hk))]
    obtain ⟨a,ha,hv⟩ := hs (W i) p b (L i) (by simp [hL]) (hj i) W s hl hb
    refine ⟨u+a,hu.add ha,?_⟩
    filter_upwards [he,hv] with x hx hy
    intro k hk
    rw [Dbar_add hu.contDiffAt ha.contDiffAt]
    rcases Finset.mem_insert.mp hk with rfl|hk'
    · rw [hy.1]
      simp [b]
    · rw [hy.2 k hk',add_zero,hx k hk']
variable [FiniteDimensional ℝ E]

theorem coordinates (hd : Module.finrank ℝ E = 2*n) (hjj : ∀ X, j (j X) = -X)
    {W : Fin n → E} (hw : BT.SpansComplex j W) :
    ∃ L : Fin n → E →L[ℝ] ℂ, (∀ i k, L i (W k) = if i = k then 1 else 0) ∧
      ∀ i x, L i (j x) = Complex.I * L i x := by
  obtain ⟨T,hT⟩ := hw.coordinates
  have hi : Function.Injective T := Function.LeftInverse.injective (g:=BT.realize j W) hT
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Fin n → ℂ) := by
    simp [hd,Module.finrank_pi_fintype,Nat.mul_comm]
  have hsur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=T.toLinearMap) hdim).mp hi
  have he (z : Fin n → ℂ) : T (BT.realize j W z) = z := by
    obtain ⟨x,rfl⟩ := hsur z
    rw [hT]
  refine ⟨fun i => (ContinuousLinearMap.proj i).comp T,?_,?_⟩
  · intro i k
    let e : Fin n → ℂ := fun r => if r = k then 1 else 0
    have hw' : BT.realize j W e = W k := by
      simp [BT.realize,e,ite_smul,apply_ite Complex.re,apply_ite Complex.im]
    rw [ContinuousLinearMap.comp_apply,← hw',he]
    rfl
  · intro i x
    have h : BT.realize j W (fun k => Complex.I*T x k) = j x := by
      conv_rhs => rw [← hT x]
      simp [BT.realize,hjj,Complex.mul_im,Complex.mul_re]
      abel
    rw [ContinuousLinearMap.comp_apply,← h,he]
    rfl

end MAKH.LocalPotential
