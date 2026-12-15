module
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
public import Mathlib.Tactic.Abel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
public import TauCeti.Analysis.Calculus.ParametricFDeriv

/-! Second variation along a smooth family of geodesics, with the
Levi-Civita curvature convention of Section 5.1. -/

@[expose] public section
noncomputable section
open Bundle Filter Module Set TauCeti.Manifold CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.AB.SecondVariation

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (F : ℝ → ℝ → M) {a s : ℝ}
local notation "LC" => leviCivitaConnection I M

abbrev Field := ∀ q r, TangentSpace I (F q r)

def Da (V : Field I F) : Field I F :=
  fun q r => alongCurve LC (fun b => F b r) (fun b => V b r) q

def Ds (V : Field I F) : Field I F :=
  fun q r => alongCurve LC (F q) (V q) r

def W : Field I F := fun q r => curveVelocity I (fun b => F b r) q
def Z : Field I F := fun q r => curveVelocity I (F q) r

def R (U V T : Field I F) : Field I F :=
  fun q r => (LC).curvatureTensor (F q r) (U q r) (V q r) (T q r)

/-- Covariant derivative of the pulled-back curvature tensor, contracted
with three fields. D denotes differentiation along one parameter. -/
def dR (D : Field I F → Field I F) (U V T : Field I F) : Field I F :=
  D (R I F U V T) - R I F (D U) V T - R I F U (D V) T - R I F U V (D T)

abbrev Regular (n : ℕ∞ω) (V : Field I F) (q r : ℝ) :=
  ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent n
    (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (V z.1 z.2)) (q,r)

private theorem ds_reg {n : ℕ} {V : Field I F} (h : Regular I F (n+1) V a s) :
    Regular I F n (Ds I F V) a s := by
  have : IsManifold I (n + 1 : ℕ∞ω) M := IsManifold.of_le (n:=∞) (by simp)
  have : ContMDiffVectorBundle (n + 1 : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n:=∞) (by simp)
  have : ContMDiffVectorBundle (n : ℕ∞ω) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n:=∞) (by simp)
  have : IsManifold I.tangent (n + 1 : ℕ∞ω) (TangentBundle I M) :=
    IsManifold.of_le (n:=∞) (by simp)
  let p := (a,s)
  let e := trivializationAt E (TangentSpace I) (F a s)
  have hc := (LC).isCovariantDerivativeOn (s := e.baseSet)
  let G := christoffelMap (finBasis ℝ E) hc
  let f := fun z : ℝ × ℝ => F z.1 z.2
  let φ := extChartAt I (F a s) ∘ f
  let w := sectionCoord ℝ (F:=E) f (fun z => V z.1 z.2) (F a s)
  have hbase : F a s ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  have hf : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I (n+1) f p :=
    (contMDiff_proj (TangentSpace I)).contMDiffAt.comp p h
  have hφ : ContDiffAt ℝ (n+1) φ p := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (mem_chart_source H (F a s))).comp p hf)
  have hw : ContDiffAt ℝ (n+1) w p :=
    contMDiffAt_iff_contDiffAt.mp <| contMDiffWithinAt_univ.mp <|
      (contMDiffWithinAt_sectionCoord_iff f (fun z => V z.1 z.2)
        hf.contMDiffWithinAt hbase).2 h.contMDiffWithinAt
  have : ContMDiffCovariantDerivativeOn E ∞ (LC).toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n:=∞) LC e.open_baseSet
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hG : ContMDiffAt I 𝓘(ℝ,E →L[ℝ] E →L[ℝ] E) ∞ G (F a s) :=
    (contMDiffOn_christoffelMap (n:=∞) (finBasis ℝ E) hc).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)
  have hs : ContDiffAt ℝ n (fun z => fderiv ℝ w z (0,1) +
      G (f z) (w z) (fderiv ℝ φ z (0,1))) p :=
    ((hw.fderiv_right (by simp)).clm_apply contDiffAt_const).add
      ((((hG.of_le (m:=n) (by simp)).comp p (hf.of_le (by simp))).contDiffAt.clm_apply
        (hw.of_le (by simp))).clm_apply
          ((hφ.fderiv_right (by simp)).clm_apply contDiffAt_const))
  apply contMDiffWithinAt_univ.mp
  apply (contMDiffWithinAt_sectionCoord_iff f (fun z => Ds I F V z.1 z.2)
    ((hf.of_le (m:=n) (by simp)).contMDiffWithinAt) hbase).1
  apply contMDiffWithinAt_univ.mpr
  apply contMDiffAt_iff_contDiffAt.mpr
  apply hs.congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h,
    hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase),
    hw.eventually (by simp), hφ.eventually (by simp)] with z hV hz hwz hφz
  obtain ⟨q,r⟩ := z
  have ht : ContMDiffAt 𝓘(ℝ,ℝ) I.tangent (n+1)
      (fun t => TotalSpace.mk' E (F q t) (V q t)) r :=
    hV.comp r (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n:=(n+1)) q)).contMDiffAt
  have hq : MDifferentiableAt 𝓘(ℝ,ℝ) I (F q) r :=
    ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp r ht).mdifferentiableAt (by simp)
  have hV' := differentiableAt_sectionCoord (F q) (V q) (ht.mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hw' := TauCeti.hasDerivAt_timeSlice_uncurry (u:=fun q r => w (q,r))
    (t:=q) (x:=r) (hwz.differentiableAt (by simp))
  have hφ' := TauCeti.hasDerivAt_timeSlice_uncurry (u:=fun q r => φ (q,r))
    (t:=q) (x:=r) (hφz.differentiableAt (by simp))
  rw [sectionCoord_apply]
  change e.continuousLinearMapAt ℝ (F q r) (alongCurve LC (F q) (V q) r) = _
  rw [← alongCurveWithin_univ, ← symmL_alongCurveInChartWithin LC (F q) (V q) hz
    hq.mdifferentiableWithinAt hV'.differentiableWithinAt,
    e.continuousLinearMapAt_symmL (R:=ℝ) hz,alongCurveInChartWithin_apply,
    derivWithin_univ,derivWithin_univ]
  have ew : sectionCoord ℝ (F:=E) (F q) (V q) (F a s) = fun t => w (q,t) := by
    funext t; unfold w; rw [sectionCoord_apply,sectionCoord_apply]
  rw [ew]
  change deriv (fun r => w (q,r)) r + G (F q r) (w (q,r)) (deriv (fun r => φ (q,r)) r) = _
  rw [hw'.deriv,hφ'.deriv]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem w_reg
    (h : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I 4 (fun z : ℝ × ℝ => F z.1 z.2) (a,s)) :
    Regular I F 3 (W I F) a s := by
  have hs : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I 4 (fun z : ℝ × ℝ => F z.2 z.1) (s,a) :=
    h.comp (s,a) (contMDiff_iff_contDiff.mpr
      (by fun_prop : ContDiff ℝ 4 fun z : ℝ × ℝ => (z.2,z.1))).contMDiffAt
  exact (hs.contMDiffAt_curveVelocity_snd (f:=fun r q => F q r) (m:=3) (by norm_num)).comp
    (a,s) (contMDiff_iff_contDiff.mpr
      (by fun_prop : ContDiff ℝ 3 fun z : ℝ × ℝ => (z.2,z.1))).contMDiffAt

private theorem a_reg {V : Field I F} (h : Regular I F 2 V a s) :
    Regular I F 1 (Da I F V) a s := by
  have hs : Regular I (fun r q => F q r) 2 (fun r q => V q r) s a :=
    h.comp (s,a) (contMDiff_iff_contDiff.mpr
      (by fun_prop : ContDiff ℝ 2 fun z : ℝ × ℝ => (z.2,z.1))).contMDiffAt
  exact (ds_reg (n:=1) I (fun r q => F q r) hs).comp (a,s) (contMDiff_iff_contDiff.mpr
    (by fun_prop : ContDiff ℝ 1 fun z : ℝ × ℝ => (z.2,z.1))).contMDiffAt

private theorem commute {V : Field I F} (h : Regular I F 2 V a s) :
    Da I F (Ds I F V) a s - Ds I F (Da I F V) a s = R I F (W I F) (Z I F) V a s :=
  alongCurve_alongCurve_sub_alongCurve_alongCurve LC (f:=F) (W:=V) h

omit [T2Space M] in
private theorem exchange
    (h : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I 4 (fun z : ℝ × ℝ => F z.1 z.2) (a,s)) :
    Da I F (Z I F) a s = Ds I F (W I F) a s := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n:=∞) (by simp)
  exact (alongCurve_curveVelocity_comm LC
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
    (f:=F) (u:=a) (v:=s)
    (h.of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num))).symm

private theorem first
    (h : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I 4 (fun z : ℝ × ℝ => F z.1 z.2) (a,s))
    (hg : ∀ᶠ q in 𝓝 a, Ds I F (Z I F) q s = 0) :
    Ds I F (Ds I F (W I F)) a s = 0 - R I F (W I F) (Z I F) (Z I F) a s := by
  have hz : Regular I F 2 (Z I F) a s := h.contMDiffAt_curveVelocity_snd (by norm_num)
  have ht : ∀ᶠ t in 𝓝 s, Da I F (Z I F) a t = Ds I F (W I F) a t := by
    have hlim : Tendsto (fun r => (a,r)) (𝓝 s) (𝓝 (a,s)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    filter_upwards [hlim.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h)]
      with r hr using exchange I F hr
  have h₁ : Da I F (Ds I F (Z I F)) a s = 0 :=
    (alongCurve_congr LC (fun q => F q s) (fun q => Ds I F (Z I F) q s) hg).trans
      (alongCurve_zero _ _ _)
  have h₂ : Ds I F (Da I F (Z I F)) a s = Ds I F (Ds I F (W I F)) a s :=
    alongCurve_congr LC (F a) (Da I F (Z I F) a) ht
  have hc := commute I F hz
  rw [h₁,h₂] at hc
  rw [← hc]; abel

omit [T2Space M] in
private theorem ds_sub {U V T : Field I F}
    (h : ∀ᶠ t in 𝓝 s, U a t = V a t - T a t)
    (hv : Regular I F 1 V a s) (ht : Regular I F 1 T a s) :
    Ds I F U a s = Ds I F V a s - Ds I F T a s := by
  have hh (A : Field I F) (ha : Regular I F 1 A a s) :
      DifferentiableAt ℝ (sectionCoord ℝ (F:=E) (F a) (A a) (F a s)) s := by
    have hb : ContMDiffAt 𝓘(ℝ,ℝ) I.tangent 1
        (fun t => TotalSpace.mk' E (F a t) (A a t)) s :=
      ha.comp s (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n:=1) a)).contMDiffAt
    exact differentiableAt_sectionCoord (F a) (A a) (hb.mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  exact (alongCurve_congr LC (F a) (U a) h).trans
    (alongCurve_sub LC (F a) (V a) (T a) (hh V hv) (hh T ht))

omit [T2Space M] in
private theorem da_neg {U T : Field I F}
    (h : ∀ᶠ b in 𝓝 a, U b s = 0 - T b s)
    (ht : Regular I F 1 T a s) :
    Da I F U a s = -Da I F T a s := by
  have hb : ContMDiffAt 𝓘(ℝ,ℝ) I.tangent 1
      (fun t => TotalSpace.mk' E (F t s) (T t s)) a :=
    ht.comp a (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n:=1) s)).contMDiffAt
  have hz : DifferentiableAt ℝ (sectionCoord ℝ (F:=E) (fun b => F b s)
      (fun b => (0 : TangentSpace I (F b s))) (F a s)) a := by
    have ez : sectionCoord ℝ (F:=E) (fun b => F b s) (fun b => (0 : TangentSpace I (F b s))) (F a s) = fun _ => (0 : E) := by
      funext b; simp [sectionCoord_apply]
    rw [ez]; exact differentiableAt_const _
  have hd := differentiableAt_sectionCoord (fun b => F b s) (fun b => T b s)
    (hb.mdifferentiableAt (by simp)) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  exact (alongCurve_congr LC (fun b => F b s) (fun b => U b s) h).trans <|
    (alongCurve_sub LC _ _ _ hz hd).trans (by rw [alongCurve_zero,zero_sub]; rfl)

/-- The initial s-derivative of the transverse acceleration at any slice
on which the initial velocity has zero second covariant derivative along the base curve. -/
theorem initial_derivative
    (h : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I 4 (fun z : ℝ × ℝ => F z.1 z.2) (a,s))
    (hp : Da I F (Da I F (Z I F)) a s = 0) :
    Ds I F (Da I F (W I F)) a s = -R I F (W I F) (Z I F) (W I F) a s := by
  have hlim : Tendsto (fun b => (b,s)) (𝓝 a) (𝓝 (a,s)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have he : ∀ᶠ b in 𝓝 a, Ds I F (W I F) b s = Da I F (Z I F) b s := by
    filter_upwards [hlim.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h)]
      with q hq using (exchange I F hq).symm
  have h₀ : Da I F (Ds I F (W I F)) a s = 0 :=
    (alongCurve_congr LC (fun b => F b s) (fun b => Ds I F (W I F) b s) he).trans hp
  have hc := commute I F (V:=W I F) ((w_reg I F h).of_le (by norm_num))
  rw [h₀,zero_sub] at hc
  exact (neg_eq_iff_eq_neg.mp hc)

/-- Second variation for a C⁴ family of geodesics on a neighbourhood.
The only differential equation assumed is the geodesic equation. -/
theorem second_jacobi
    (h : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) I 4 (fun z : ℝ × ℝ => F z.1 z.2) (a,s))
    (hg : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,s), Ds I F (Z I F) z.1 z.2 = 0) :
    let w := W I F
    let z := Z I F
    let y := Da I F w
    Ds I F (Ds I F y) a s + R I F y z z a s =
      -dR I F (Ds I F) w z w a s - dR I F (Da I F) w z z a s -
        4 • R I F w z (Ds I F w) a s := by
  intro w z y
  have hw : Regular I F 3 w a s := w_reg I F h
  have hz : Regular I F 3 z a s := h.contMDiffAt_curveVelocity_snd (by norm_num)
  have hs := ds_reg (n:=2) I F hw
  have h₂ := commute I F hs
  have hs' : Regular I F 1 (Da I F (Ds I F w)) a s := by
    exact a_reg I F hs
  have href := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h
  have hlim : Tendsto (fun b => (b,s)) (𝓝 a) (𝓝 (a,s)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have hf : ∀ᶠ b in 𝓝 a, Ds I F (Ds I F w) b s = 0 - R I F w z z b s := by
    filter_upwards [hlim.eventually href,hlim.eventually hg.eventually_nhds] with b hb hgb
    have hlim' : Tendsto (fun q => (q,s)) (𝓝 b) (𝓝 (b,s)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    exact first I F hb (hlim'.eventually hgb)
  have hR (U : Field I F) (hu : Regular I F 3 U a s) :
      Regular I F 1 (R I F w z U) a s :=
    (LC).contMDiffAt_curvatureTensor (f:=fun p : ℝ × ℝ => F p.1 p.2)
      (U:=fun p => w p.1 p.2) (W:=fun p => z p.1 p.2) (σ:=fun p => U p.1 p.2)
      (by simp) (hw.of_le (by norm_num)) (hz.of_le (by norm_num)) (hu.of_le (by norm_num))
  have h₃ := da_neg I F hf (hR z hz)
  have hlim' : Tendsto (fun t => (a,t)) (𝓝 s) (𝓝 (a,s)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hsub : ∀ᶠ t in 𝓝 s, Ds I F y a t = Da I F (Ds I F w) a t - R I F w z w a t := by
    filter_upwards [hlim'.eventually href] with t ht
    have hqt := commute I F (V:=w) (a:=a) (s:=t) ((w_reg I F ht).of_le (by norm_num))
    change Ds I F (Da I F w) a t = Da I F (Ds I F w) a t - R I F (W I F) (Z I F) w a t
    rw [← hqt]; abel
  have h₄ := ds_sub I F hsub hs' (hR w hw)
  have hB := (LC).curvatureTensor_cyclic_eq_zero (torsion_leviCivitaConnection_eq_zero I)
    (F a s) (Ds I F w a s) (z a s) (w a s)
  rw [(LC).curvatureTensor_antisymm (F a s) (z a s) (w a s), LinearMap.neg_apply] at hB
  have hB' : R I F (Ds I F w) z w a s + R I F w (Ds I F w) z a s =
      R I F w z (Ds I F w) a s := by
    unfold R
    rw [← sub_eq_zero]
    convert hB using 1
    abel
  rw [h₄,show Ds I F (Da I F (Ds I F w)) a s =
    Da I F (Ds I F (Ds I F w)) a s - R I F w z (Ds I F w) a s by
      rw [← show Da I F (Ds I F (Ds I F w)) a s - Ds I F (Da I F (Ds I F w)) a s =
        R I F w z (Ds I F w) a s from h₂]; abel, h₃]
  have heta : Da I F z a s = Ds I F w a s := exchange I F h
  have hzero : Ds I F z a s = 0 := hg.self_of_nhds
  simp only [dR,Pi.sub_apply]
  rw [show R I F w (Ds I F z) w a s = 0 by simp [R,hzero],
      show R I F w (Da I F z) z a s = R I F w (Ds I F w) z a s by simp [R,heta],
      show R I F w z (Da I F z) a s = R I F w z (Ds I F w) a s by simp [R,heta]]
  rw [show R I F (Ds I F w) z w a s = R I F w z (Ds I F w) a s - R I F w (Ds I F w) z a s
      from eq_sub_of_add_eq hB']
  unfold y
  abel
end MAKH.AB.SecondVariation
