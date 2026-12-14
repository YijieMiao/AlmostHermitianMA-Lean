module
import MAKH

open Set MeasureTheory TopologicalSpace TauCeti.PDE MAKH.CTW
open scoped ContDiff ENNReal

variable {d : Type*} [Fintype d]
local notation "F₀" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

example {Ω : Opens F₀} (a : F₀ → Matrix d d ℝ) (b : F₀ → F₀)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x =>
      (∑ j, (∑ i, fderiv ℝ (fun z => a z i j) x (e i)) • e j) - b x) Ω :=
  energy_drift_smooth a b ha hb

variable [DecidableEq d]

example {K : Set F₀} (hK : IsCompact K) (a : F₀ → Matrix d d ℝ)
    (ha : ContinuousOn a K) (hp : ∀ x ∈ K, (a x).PosDef) :
    ∃ lo hi : ℝ, UniformlyEllipticOn K a lo hi :=
  energy_elliptic_compact hK a ha hp

example {Ω : Opens F₀} {x : F₀} (hx : x ∈ Ω)
    (a : F₀ → Matrix d d ℝ) (β : F₀ → F₀) (c f : F₀ → ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) (hβ : ContDiffOn ℝ ∞ β Ω)
    (hc : ContDiffOn ℝ ∞ c Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hp : ∀ x ∈ Ω, (a x).PosDef) :
    ∃ (V : Opens F₀) (lo hi : ℝ), V ≤ Ω ∧ x ∈ V ∧ UniformlyEllipticOn (V : Set _) a lo hi ∧
      MemLp (fun x => energyIntegrand (a x) (β x) (c x)) ⊤ (volume.restrict (V : Set _)) ∧
      MemLp f 2 (volume.restrict (V : Set _)) :=
  local_energy_bounds hx a β c f ha hβ hc hf hp
