module

public import NullPenrose.Restart.ExtensionOneForm
public import NullPenrose.Restart.ExtensionNormalizePositive
public import NullPenrose.Restart.CornerStereoPair
public import NullPenrose.Restart.ExtensionInitial

/-!
# Free transverse gravitational and electromagnetic data on the common sphere
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

namespace Seed

open NullPenrose.Curvature (jacMat pullMetric)
open GaugeData.Leg
open Continuation (angularPart)
open scoped Matrix.Norms.Operator

variable {K : MetricFamily} {E : PotentialFamily} {p : Spacetime} {r s : Index}
    {g : Spacetime → Mat} {a : Spacetime → Spacetime}

/-- Normalized long-leg data. Only the expansion, mixed and electric
contractions of the transverse derivatives enter the optical constraints. -/
structure Long (ν : ℝ) (O : Set ℝ) (G : MetricFamily) (A : PotentialFamily) : Prop where
  patch : LegPatch 1 0 O univ G A
  zero : 0 ∈ O
  traces : Traces 1 0 O G A
  positive : ScreenPositive 1 0 O univ G
  equations : DataEquations 1 0 ν O univ G A
  normal : ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 → A i p 1 = 0
  torsion : ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 →
    ∀ r ∈ screen 1 0, pdM (G i) p 1 0 r = 0

/-- The two radiative data are independent of the long-leg extensions.
Only their values at the common sphere enter the construction. -/
structure Free (G K : MetricFamily) (E : PotentialFamily) : Prop where
  tensor : ∀ i, matrixSmooth (K i)
  symmetric : ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 → (K i p).IsSymm
  tracefree : ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 →
    angularTrace 1 0 (G i p) (fun r s => K i p r s) = 0
  radiation : ∀ i, ContDiff ℝ ∞ (E i)
  tangential : ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 → E i p 0 = 0 ∧ E i p 1 = 0
  natural : ∀ i j, ∀ p ∈ Stereo.domain i j, p 0 = 0 → p 1 = 0 →
    K i p = pullMetric (Φ i j) (K j) p ∧ E i p = Rechart.pullOne (Φ i j) (E j) p

def shearRow (g k : Spacetime → Mat) (p : Spacetime) : Mat :=
  angularPart ((2:ℝ) • k p + expansion 1 0 (g p) (pdM g p) 1 • g p)

def metricSeed (G K : MetricFamily) (i : Bool) (p : Spacetime) :=
  G i (corner p) + p 1 • shearRow (G i) (K i) (corner p) +
    p 0 • angularPart (pdM (G i) (corner p) 0)

def radiationRow (a e : Spacetime → Spacetime) (p : Spacetime) : Spacetime :=
  e p + Pi.single 0 (pdA a p 1 0)

def potentialSeed (A E : PotentialFamily) (i : Bool) (p : Spacetime) :=
  A i (corner p) + p 1 • radiationRow (A i) (E i) (corner p) +
    p 0 • Pi.single 1 (pdA (A i) (corner p) 0 1)

theorem corner_eq (hp : p 0 = 0) (hq : p 1 = 0) : corner p = p := by
  ext i
  fin_cases i <;> simp [corner,retime,hp,hq]

theorem corner_update (p : Spacetime) (t : ℝ) (r : Index) (hr : r = 0 ∨ r = 1) :
    corner (update p r t) = corner p := by
  ext i
  rcases hr with rfl|rfl <;> fin_cases i <;> rfl

theorem metric_eq (G K : MetricFamily) (i : Bool) (hp : p 0 = 0) (hq : p 1 = 0) :
    metricSeed G K i p = G i p := by
  simp [metricSeed,corner_eq hp hq,hp,hq]

theorem potential_eq (A E : PotentialFamily) (i : Bool) (hp : p 0 = 0) (hq : p 1 = 0) :
    potentialSeed A E i p = A i p := by
  simp [potentialSeed,corner_eq hp hq,hp,hq]

theorem potential_zero : potentialSeed 0 0 = 0 := by
  funext i p
  ext j
  simp [potentialSeed,radiationRow,pdA,RadialChart.pd]

theorem metric_pd_zero (G K : MetricFamily) (i : Bool) (p : Spacetime) :
    pdM (metricSeed G K i) p 0 = angularPart (pdM (G i) (corner p) 0) := by
  ext r s
  simp only [pdM,of_apply,RadialChart.pd,metricSeed,corner_update _ _ _ (Or.inl rfl),
    update_self,update_of_ne (by decide : (1:Index) ≠ 0),Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact ((hasDerivAt_id' (p 0)).mul_const _ |>.const_add _).deriv.trans (one_mul _)

theorem metric_pd_one (G K : MetricFamily) (i : Bool) (p : Spacetime) :
    pdM (metricSeed G K i) p 1 = shearRow (G i) (K i) (corner p) := by
  ext r s
  simp only [pdM,of_apply,RadialChart.pd,metricSeed,corner_update _ _ _ (Or.inr rfl),
    update_self,update_of_ne (by decide : (0:Index) ≠ 1),Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact (((hasDerivAt_id' (p 1)).mul_const _ |>.const_add _).add_const _).deriv.trans (one_mul _)

theorem potential_pd_zero (A E : PotentialFamily) (i : Bool) (p : Spacetime) (r : Index) :
    pdA (potentialSeed A E i) p 0 r = (Pi.single 1 (pdA (A i) (corner p) 0 1) : Spacetime) r := by
  simp only [pdA,of_apply,RadialChart.pd,potentialSeed,corner_update _ _ _ (Or.inl rfl),
    update_self,update_of_ne (by decide : (1:Index) ≠ 0),Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  exact ((hasDerivAt_id' (p 0)).mul_const _ |>.const_add _).deriv.trans (one_mul _)

theorem potential_pd_one (A E : PotentialFamily) (i : Bool) (p : Spacetime) (r : Index) :
    pdA (potentialSeed A E i) p 1 r = radiationRow (A i) (E i) (corner p) r := by
  simp only [pdA,of_apply,RadialChart.pd,potentialSeed,corner_update _ _ _ (Or.inr rfl),
    update_self,update_of_ne (by decide : (0:Index) ≠ 1),Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  exact (((hasDerivAt_id' (p 1)).mul_const _ |>.const_add _).add_const _).deriv.trans (one_mul _)

theorem angular_row_zero (M : Mat) (r : Index) (hr : r = 0 ∨ r = 1) (s : Index) :
    angularPart M r s = 0 := by
  rcases hr with rfl | rfl <;> simp [angularPart,mem_screen]

theorem angular_row (M : Mat) (hr : r ∈ screen 1 0) (hs : s ∈ screen 1 0) :
    angularPart M r s = M r s := by
  rw [angularPart,of_apply,screen_swap,ite_eq_left ⟨hr,hs⟩]

theorem metric_seed_symmetric (h : Long ν O G A) (k : Free G K E)
    (i : Bool) (p : Spacetime) : (metricSeed G K i p).IsSymm := by
  have hd : (pdM (G i) (corner p) 0).IsSymm := by
    ext r s
    change RadialChart.pd _ (fun z => G i z s r) _ = RadialChart.pd _ (fun z => G i z r s) _
    simp_rw [(fun z => (h.patch.symmetric i z).apply r s)]
  have hg := h.patch.symmetric i (corner p)
  have hk := k.symmetric i (corner p) rfl rfl
  exact (hg.add ((Continuation.Adjust.screen_symm
    ((hk.smul (2:ℝ)).add (hg.smul _))).smul _)).add
      ((Continuation.Adjust.screen_symm hd).smul _)

theorem smooth_expansion (h : Long ν O G A) (i : Bool) :
    ContDiff ℝ ∞ (fun p => expansion 1 0 (G i (corner p)) (pdM (G i) (corner p)) 1) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  have he := Rechart.local_jet (fun r s => (h.patch.metric i r s).contDiffAt)
    (h.patch.block i (corner p) ⟨rfl,h.zero,mem_univ _⟩).unit
    (h.patch.potential i).contDiffAt
  have hi (r s : Index) : ContDiffAt ℝ ∞ (fun z => (G i z)⁻¹ r s) (corner p) :=
    (GaugeData.FirstJet.I_smooth r s).contDiffAt.comp _ he
  refine ContDiffAt.div_const (ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ => ?_) 2
  exact ((hi r s).comp p corner_smooth.contDiffAt).mul
    ((pdM_smooth (h.patch.metric i) 1 r s).comp corner_smooth).contDiffAt

theorem angular_smooth {g : Spacetime → Mat} (hg : matrixSmooth g) :
    matrixSmooth (fun p => angularPart (g p)) := by
  intro r s
  by_cases h : r ∈ screen 0 1 ∧ s ∈ screen 0 1
  · simp only [angularPart,of_apply,ite_eq_left h]; exact hg r s
  simp only [angularPart,of_apply,ite_eq_right h]
  exact contDiff_const

theorem metric_smooth (h : Long ν O G A) (k : Free G K E) (i : Bool) :
    matrixSmooth (metricSeed G K i) := by
  have hg := h.patch.metric i
  have hs : matrixSmooth (fun p => shearRow (G i) (K i) (corner p)) := by
    apply angular_smooth
    intro r s
    exact (contDiff_const.mul ((k.tensor i r s).comp corner_smooth)).add
      ((smooth_expansion h i).mul ((hg r s).comp corner_smooth))
  have ht := angular_smooth (pdM_smooth hg 0)
  intro r s
  exact (((hg r s).comp corner_smooth).add
    ((contDiff_apply ℝ (fun _ : Index => ℝ) 1).mul (hs r s))).add
      ((contDiff_apply ℝ (fun _ : Index => ℝ) 0).mul ((ht r s).comp corner_smooth))

theorem single_smooth {f : Spacetime → ℝ} (hf : ContDiff ℝ ∞ f) (r : Index) :
    ContDiff ℝ ∞ (fun p => (Pi.single r (f p) : Spacetime)) := by
  apply contDiff_pi.mpr
  intro s
  by_cases h : s = r
  · simp only [h,Pi.single_eq_same]
    exact hf
  simp only [Pi.single_eq_of_ne h]
  exact contDiff_const

theorem potential_smooth (h : Long ν O G A) (k : Free G K E) (i : Bool) :
    ContDiff ℝ ∞ (potentialSeed A E i) := by
  have ha := h.patch.potential i
  have hh (r s : Index) : ContDiff ℝ ∞ (fun p => pdA (A i) (corner p) r s) :=
    (pd_smooth (contDiff_pi.mp ha s) r).comp corner_smooth
  have hv := (k.radiation i).comp corner_smooth
  exact ((ha.comp corner_smooth).add ((contDiff_apply ℝ (fun _ : Index => ℝ) 1).smul
    (hv.add (single_smooth (hh 1 0) 0)))).add
      ((contDiff_apply ℝ (fun _ : Index => ℝ) 0).smul (single_smooth (hh 0 1) 1))

end Seed

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
