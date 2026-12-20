module

public import NullPenrose.Characteristic.QuasilinearFlatExterior
public import NullPenrose.Characteristic.QuasilinearFrozenWave

/-!
# The characteristic legs for the quasilinear perturbation

The background null conditions give the sign of the two energy fluxes.
The frozen residual estimate then forces equality with the background
to every order on both legs.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Point → Space} {C : Point → Coeff} {p : Point} {k d b L M ε : ℝ}

def matrixAt (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (B : Point → Space)
    (C : Point → Coeff) (i : Axis) (p : Point) := symbol F (B p) (C p) i

def energyAt (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (C : Point → Coeff) (p : Point) := energy (F := F) (C p)

/-- The covector dT + k dz is null or timelike for the normalized
principal part. -/
def Nonspacelike (B : Space) (C : Coeff) (k : ℝ) : Prop :=
  C 0 0 * k^2 ≤ 1 - k * B 0

theorem axis_condition (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (hc : Symmetric (C p)) (hp : Positive (C p))
    (h : phase k d p = 0 → Nonspacelike (B p) (C p) k) :
    AxisCondition (energyAt F C) (matrixAt F B C) k d p := by
  intro hφ x
  have hx := h hφ
  unfold Nonspacelike at hx
  have he := flux_nonnegative (B := B p) (n := Pi.single 0 (-k))
    hc hp zero_lt_one (by
      simp [Pi.single_apply]
      linarith) x
  simp [Pi.single_apply] at he
  simp only [normal, energyAt, matrixAt, sub_apply, smul_apply, smul_eq_mul, flux,
    ContinuousLinearMap.comp_apply]
  linarith

theorem regular_waves (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (hB : ContDiffAt ℝ 1 B p) (hC : ContDiffAt ℝ 1 C p)
    (hc : Symmetric (C p)) (hp : Positive (C p)) :
    Symmetrizes (energyAt F C) (matrixAt F B C) p := by
  have hS : ContDiff ℝ 1 (energy (F := F)) := energy_smooth.of_le (by simp)
  have hd (j : Axis) : ContDiff ℝ 1 (fun y : Space × Coeff => symbol F y.1 y.2 j) :=
    (symbol_smooth F contDiff_fst contDiff_snd j).of_le (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hS.contDiffAt.comp _ hC
  · exact fun j => (hd j).contDiffAt.comp _ (hB.prodMk hC)
  · exact energy_symm hc
  · exact fun _ hx => energy_pos hp hx
  · intro j x y
    simp only [flux,energyAt,matrixAt,ContinuousLinearMap.comp_apply]
    exact energy_principal (B p) (C p) j x y

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : Equation F V} {w : Point → F} {v : Point → V} {a c t ρ δ : ℝ}

/-- Null faces in the original (unwrapped) longitudinal chart. The
background is evaluated at zero perturbation. -/
def Equation.CausalAxes (Q : Equation F V) (L t : ℝ) : Prop :=
  ∀ p : Point, p.1 ∈ Icc 0 t →
    (p.1 = L * p.2 0 → Nonspacelike (Q.B (p,0)) (Q.C (p,0)) (-L)) ∧
    (p.1 = -L * p.2 0 → Nonspacelike (Q.B (p,0)) (Q.C (p,0)) L)

def QuadrantSupport (v : Point → V) (L t : ℝ) : Prop :=
  ∀ p : Point, p.1 ∈ Icc 0 t → p.2 0 ∈ Icc (-(1/2) : ℝ) (1/2) →
    (p.1 < L * p.2 0 ∨ p.1 < -L * p.2 0) → v p = 0

def shiftBack (p : Point) := translate p (Pi.single 0 (-1))

@[simp] theorem shiftBack_z (p : Point) : (shiftBack p).2 0 = p.2 0 - 1 := by
  simp [shiftBack, translate, sub_eq_add_neg]

omit [NormedSpace ℝ V] in
theorem QuadrantSupport.exterior (h : QuadrantSupport v L t)
    (hv : ∀ p z, v (translate p z) = v p) (hp : p ∈ slab t 0 1)
    (he : exterior L p) : v p = 0 := by
  have hz := slab_z hp
  rcases le_total (p.2 0) (1/2) with hs | hs
  · exact h p (slab_time hp) ⟨by linarith [hz.1],hs⟩ (Or.inl he.1)
  rw [← hv p (Pi.single 0 (-1))]
  refine h (shiftBack p) (slab_time (p := p) hp) ?_ (Or.inr ?_)
  · rw [shiftBack_z]
    exact ⟨by linarith,by linarith [hz.2]⟩
  rw [shiftBack_z]
  change p.1 < _
  linarith [he.2]

namespace Equation

theorem Hyperbolic.axes (h : Q.Hyperbolic a b ρ) (ha : a < 0) (ht : t < b)
    (hc : Q.CausalAxes L t) (p : Point) (hp : p ∈ slab t 0 1) :
    AxisCondition (fun p => Q.weight (p,0)) (fun j p => Q.matrix j (p,0)) (-L) 0 p ∧
      AxisCondition (fun p => Q.weight (p,0)) (fun j p => Q.matrix j (p,0)) L L p := by
  have hs := slab_time hp
  have hm : p.1 ∈ Icc a b := ⟨ha.le.trans hs.1,hs.2.trans ht.le⟩
  have hz : ‖(0 : F)‖ ≤ ρ := by simpa using h.radius.le
  have ax (k d : ℝ) := axis_condition F (k := k) (d := d) (B := fun q => Q.B (q,0)) (C := fun q => Q.C (q,0))
    (p := p) (h.symmetric p hm 0 hz) (h.positive p hm 0 hz)
  constructor
  · exact ax (k := -L) (d := 0) (fun e => (hc p hs).1 (by unfold phase at e; linarith))
  · apply ax (k := L) (d := L)
    intro e
    have hv := (hc (shiftBack p) hs).2 (by
      rw [shiftBack_z]
      change p.1 = _
      unfold phase at e
      linarith)
    simpa only [shiftBack,h.B.periodic,h.C.periodic] using hv

/-- The actual wave perturbation vanishes on the wrapped exterior. Both
finite propagation and the estimate for the frozen residual are derived. -/
theorem Solves.zero_exterior (hw : Q.Solves v a b c δ w) (h : Q.Hyperbolic a b ρ)
    (ha : a < 0) (hc : 0 ≤ c) (ht : t < b) (hL : 0 < L) (htL : t ≤ L)
    (haxes : Q.CausalAxes L t) (hv : ∀ p z, v (translate p z) = v p)
    (hs : QuadrantSupport v L t)
    (p : Point) (hp : p.1 ∈ Icc 0 t) (he : exterior L p) : w p = 0 := by
  have hb := hp.1.trans_lt (hp.2.trans_lt ht)
  have hy := h.cylinder hw ha hb hc ht 0 1
  obtain ⟨M,hm⟩ := h.residual_bound hw ha ht 0 1
  have hz := hy.exterior (M := M) hL htL (fun q hq => (h.axes ha ht haxes q hq).1)
    (fun q hq => (h.axes ha ht haxes q hq).2)
    (fun q hq hq' _ => hm q hq (hs.exterior hv hq hq')) hp (x := p.2) he
  exact congrArg Prod.fst hz

/-- Equality to every order with the prescribed background on both
closed legs, including their corner. -/
theorem Solves.closed_legs (hw : Q.Solves v a b c δ w) (h : Q.Hyperbolic a b ρ)
    (ha : a < 0) (hc : 0 ≤ c) (ht : t < b) (hL : 0 < L) (htL : t ≤ L)
    (haxes : Q.CausalAxes L t) (hv : ∀ p z, v (translate p z) = v p)
    (hs : QuadrantSupport v L t) (p : Point) (hp : p.1 ∈ Icc 0 t)
    (hz : p.2 0 ∈ Icc (-(1/2) : ℝ) (1/2)) (he : p.1 ≤ L * |p.2 0|) :
    ∀ n, iteratedFDeriv ℝ n w p = 0 := by
  exact exterior_flat hL ha hw.periodic
    (fun q hq => hw.initial q ⟨⟨hq.1,hq.2.trans_le hc⟩,mem_univ _⟩)
    (hw.zero_exterior h ha hc ht hL htL haxes hv hs)
    (hw.smooth p ⟨⟨ha.trans_le hp.1,hp.2.trans_lt ht⟩,mem_univ _⟩) hp hz he

end Equation

end Wave

end NullPenrose.Characteristic.Quasilinear
