module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

/-!
# Spatial difference grids for symmetric hyperbolic evolution
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

abbrev Axis := Fin 3
abbrev Space := Axis → ℝ
abbrev Point := ℝ × Space
abbrev Grid (N : ℕ) := Axis → ZMod N

def translate (p : Point) (z : Axis → ℤ) : Point :=
  (p.1, fun j => p.2 j + (z j : ℝ))

def gridPoint {N : ℕ} [NeZero N] (i : Grid N) : Space :=
  fun j => (i j).val / (N : ℝ)

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {N : ℕ}

def diff (j : Axis) (u : Grid N → F) (i : Grid N) :=
  (N:ℝ) • (u (i + Pi.single j 1) - u i)

def jet : List Axis → (Grid N → F) → Grid N → F
  | [], u => u
  | j :: w, u => diff j (jet w u)

def central (j : Axis) (u : Grid N → F) (i : Grid N) :=
  (2:ℝ)⁻¹ • (diff j u i + diff j u (i - Pi.single j 1))

def rms [NeZero N] (u : Grid N → F) : ℝ :=
  √((∑ i, ‖u i‖^2) / Fintype.card (Grid N))

abbrev MatrixField (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Axis → Point × F → (F →L[ℝ] F)

structure Coefficients (A : MatrixField F) (f : Point × F × V → F) (v : Point → V) : Prop where
  matrix : ∀ j, ContDiff ℝ ∞ (A j)
  source : ContDiff ℝ ∞ f
  forcing : ContDiff ℝ ∞ v
  matrix_period : ∀ j p z y, A j (translate p z,y) = A j (p,y)
  source_period : ∀ p z y w, f (translate p z,y,w) = f (p,y,w)
  forcing_period : ∀ p z, v (translate p z) = v p

def rhs [NeZero N] (A : MatrixField F) (f : Point × F × V → F) (v : Point → V)
    (t : ℝ) (u : Grid N → F) (i : Grid N) : F :=
  (∑ j, A j ((t,gridPoint i),u i) (central j u i)) +
    f ((t,gridPoint i),u i,v (t,gridPoint i))

structure Solution (A : MatrixField F) (f : Point × F × V → F) (v : Point → V)
    (a b δ : ℝ) (u : Point → F) : Prop where
  initial : ∀ x, u (a,x) = 0
  continuous : ContinuousOn u (Icc a b ×ˢ univ)
  smooth : ∀ p ∈ Ioo a b ×ˢ (univ : Set Space), ContDiffAt ℝ ∞ u p
  periodic : ∀ p z, u (translate p z) = u p
  equation : ∀ p ∈ Ioo a b ×ˢ (univ : Set Space),
    fderiv ℝ u p (1,0) =
      (∑ j, A j (p,u p) (fderiv ℝ u p (0,Pi.single j 1))) + f (p,u p,v p)
  value : ∀ p ∈ Icc a b ×ˢ (univ : Set Space), ‖u p‖ ≤ δ
  time : ∀ p ∈ Ioo a b ×ˢ (univ : Set Space), ‖fderiv ℝ u p (1,0)‖ ≤ δ
  space : ∀ p ∈ Ioo a b ×ˢ (univ : Set Space), ∀ j, ‖fderiv ℝ u p (0,Pi.single j 1)‖ ≤ δ

def Compactness (F V : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ {A : MatrixField F} {f : Point × F × V → F} {v : Point → V} {a b δ : ℝ},
    a < b → 0 < δ → Coefficients A f v →
    ∀ U W : ∀ (N : ℕ) [NeZero N], ℝ → Grid N → F,
      (∀ (N : ℕ) [NeZero N], U N a = 0) →
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, HasDerivAt (U N) (W N t) t) →
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, W N t = rhs A f v t (U N t)) →
      (∀ k : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b,
        ∀ w : List Axis, w.length ≤ k → ∀ i,
          ‖jet w (U N t) i‖ ≤ K ∧ ‖jet w (W N t) i‖ ≤ K) →
      (∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, ∀ i, ‖U N t i‖ ≤ δ ∧
        ‖W N t i‖ ≤ δ ∧ ∀ j, ‖diff j (U N t) i‖ ≤ δ) →
      ∃ u : Point → F, Solution A f v a b δ u ∧
        ∀ t ∈ Icc a b, (∀ (N : ℕ) [NeZero N], U N t = 0) → ∀ x, u (t,x) = 0

end NullPenrose.Characteristic.Quasilinear
