module

public import NullPenrose.Characteristic.BondiDyonic
public import NullPenrose.Uniformization.SachsDominant
public import NullPenrose.Uniformization.SachsGraphMetric

/-!
# Einstein and Maxwell currents in a Bondi–Sachs spacetime

The Einstein row is the metric pairing with the actual curvature current.
The Maxwell stress is computed from the full four-dimensional two-form.
Both are evaluated in an oriented null frame of the luminosity metric.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

open SachsGraph

variable (M : Sachs.Metric) (W U : EM.TwoForm) (r : ℝ) (x : Sph) (u v : V3)

def dyadFrame : Tetrad :=
  ⟨ell,M.n (Sachs.point r x),horizontal (r⁻¹ • u),horizontal (r⁻¹ • v)⟩

def contracted (T : Tetrad) (y a : Event) :=
  2 * (W.product T y T.l a - M.g y T.l a / 4 * T.trace (W.product T y))

def row (T : Tetrad) (a : Event) :=
  -M.g (Sachs.point r x) (M.current r x) a - contracted M W T (Sachs.point r x) a

def energy (T : Tetrad) : Prop :=
  ∀ (α β i j : ℝ), 0 ≤ α → 0 ≤ β → i^2+j^2 ≤ 2*α*β →
    0 ≤ row M W r x T (α • T.l + β • T.n + i • T.u + j • T.v)

/-- A single oriented orthonormal frame suffices at each point. -/
structure Electromagnetic (X : Luminosity.Fields) (a : ℝ) : Prop where
  field : ∀ r, a < r → ∀ x : Sph, W.ClosedAt (Sachs.point r x)
  companion : ∀ r, a < r → ∀ x : Sph, U.ClosedAt (Sachs.point r x)
  null : ∀ r, a < r → ∀ x : Sph, ∃ u v,
    Dyad x (SachsGraph.metric X r (pt x)) u v ∧ crossProduct u v = pt x ∧
      W.Complement U (dyadFrame M r x u v) (Sachs.point r x) (-1) ∧
        energy M W r x (dyadFrame M r x u v)
  radiative : ScaledOrder 1 2 U.radiation
  dual_radiative : ScaledOrder 1 2 W.radiation

lemma linear (T : Tetrad) : IsLinearMap ℝ (row M W r x T) := by
  constructor
  · intro a b
    simp only [row,contracted,M.g_add',(W.product_linear T _ _).map_add]
    ring
  · intro c a
    simp only [row,contracted,M.g_smul',(W.product_linear T _ _).map_smul,smul_eq_mul]
    ring

variable {M W r x}

lemma energy.cone {T : Tetrad} (h : energy M W r x T) :
    let f := row M W r x T
    0 ≤ f T.l ∧ 0 ≤ f T.n ∧ f T.u^2 + f T.v^2 ≤ 2 * f T.l * f T.n := by
  let f := row M W r x T
  have hf : IsLinearMap ℝ f := linear M W r x T
  have hl : 0 ≤ f T.l := by
    simpa [f] using h 1 0 0 0 (by norm_num) le_rfl (by norm_num)
  have hn : 0 ≤ f T.n := by
    simpa [f] using h 0 1 0 0 le_rfl (by norm_num) (by norm_num)
  refine ⟨hl,hn,?_⟩
  change f T.u ^ 2 + f T.v ^ 2 ≤ 2 * f T.l * f T.n
  rw [show 2 * f T.l = 4 * (f T.l/2) by ring]
  apply Horizon.quadratic_test (by positivity) (by positivity)
  intro t
  have he := h ((f T.u^2 + f T.v^2)/2) (t^2) (-(t*f T.u)) (-(t*f T.v))
    (by positivity) (by positivity) (by apply le_of_eq; ring)
  change 0 ≤ f _ at he
  simp only [hf.map_add,hf.map_smul,smul_eq_mul] at he
  linarith only [he]

variable {a : ℝ} {u v : V3} (hm : M.Regular a) (hr : a < r)

local notation "T" => dyadFrame M r x u v
local notation "y" => Sachs.point r x

include hm hr

lemma stress_ll :
    contracted M W (T) (y) (T).l =
      2 * (W.F (y) (T).l (T).u ^ 2 + W.F (y) (T).l (T).v ^ 2) := by
  have hl : M.g (y) (T).l (T).l = 0 := (hm.cut hr x).null.1
  rw [contracted,hl]
  simp only [EM.TwoForm.product,Tetrad.contract,W.self]
  ring

lemma stress_ln :
    contracted M W (T) (y) (T).n =
      W.F (y) (T).l (T).n ^ 2 + W.F (y) (T).u (T).v ^ 2 := by
  have hl : M.g (y) (T).l (T).n = -1 := (hm.cut hr x).null.2.2.1
  rw [contracted,hl,W.invariant]
  simp only [EM.TwoForm.product,Tetrad.contract,W.self,W.skew (y) (T).n (T).l]
  ring

lemma stress_lu :
    contracted M W (T) (y) (T).u =
      2 * (W.F (y) (T).l (T).n * W.F (y) (T).l (T).u +
        W.F (y) (T).u (T).v * W.F (y) (T).l (T).v) := by
  have hl : M.g (y) (T).l (T).u = 0 := ((hm.cut hr x).null.2.2.2 (r⁻¹ • u)).2
  rw [contracted,hl]
  simp only [EM.TwoForm.product,Tetrad.contract,W.self,W.skew (y) (T).u (T).l]
  ring

lemma stress_lv :
    contracted M W (T) (y) (T).v =
      2 * (W.F (y) (T).l (T).n * W.F (y) (T).l (T).v -
        W.F (y) (T).u (T).v * W.F (y) (T).l (T).u) := by
  have hl : M.g (y) (T).l (T).v = 0 := ((hm.cut hr x).null.2.2.2 (r⁻¹ • v)).2
  rw [contracted,hl]
  simp only [EM.TwoForm.product,Tetrad.contract,W.self,W.skew (y) (T).v (T).l,
    W.skew (y) (T).v (T).u]
  ring

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
