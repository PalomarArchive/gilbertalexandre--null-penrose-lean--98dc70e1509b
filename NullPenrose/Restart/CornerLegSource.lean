module

public import NullPenrose.Restart.CornerHierarchy
public import NullPenrose.Restart.CornerDevelopment
public import NullPenrose.Characteristic.LegLow

/-!
# The projected affine hierarchy for the actual reduced Einstein–Maxwell source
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

namespace Einstein

open scoped Matrix.Norms.Operator

namespace Hierarchy

open GaugeData (axisWeight LinearAlong SourceWeight)
open Leg (Parameters generator)

variable {u v i j : Index} {k : ℤ} {x y : Value}

def corrected (u : Index) (d : Slot → Value) (y : Value) : Slot → Value :=
  fun i => d i + if i = u then y else 0

def line (u v : Index) (k : ℤ) (d : Slot → Value) (y w : Value)
    (t : ℝ) := corrected u d (y + t • project u v k w)

theorem corrected_self (u : Index) (d : Slot → Value) (y : Value) :
    corrected u d y u = d u + y := by simp [corrected]

theorem corrected_other (hi : i ≠ u) (d : Slot → Value) (y : Value) :
    corrected u d y i = d i := by simp [corrected,hi]

theorem metric_line (u v : Index) (k : ℤ) (d : Slot → Value) (y w : Value)
    (t : ℝ) (i j : Index) :
    dg (line u v k d y w t) u i j = dg d u i j + (entry i j y +
      t * (if weightG u v i j = k then entry i j w else 0)) := by
  change entry i j (line u v k d y w t u) = _
  rw [line,corrected_self,map_add,map_add,map_smul,smul_eq_mul,metric_project]
  rfl

theorem potential_line (u v : Index) (k : ℤ) (d : Slot → Value) (y w : Value)
    (t : ℝ) (i : Index) :
    da (line u v k d y w t) u i = da d u i + (oneForm i y +
      t * (if weightA u v i = k then oneForm i w else 0)) := by
  change oneForm i (line u v k d y w t u) = _
  rw [line,corrected_self,map_add,map_add,map_smul,smul_eq_mul,potential_project]
  rfl

structure Restricted (u v : Index) (B : GaugeData) (p : Slice) (g : Value)
    (d : Slot → Value) : Prop where
  jet : GaugeData.Leg.BlockJet u v (metricL g) (dg d)
  product : GaugeData.Leg.ProductFrame u v B (toChart p)
  affine : dg d u v v = 0
  tangent : ∀ x, x ≠ u → da d x v = 0

variable {B : GaugeData} {p : Slice} {g : Value} {d : Slot → Value}

theorem Restricted.path (h : Restricted u v B p g d)
    (hk : 1 ≤ k) (hy : Through u v 0 y 0) (w : Value) :
    GaugeData.AxisPath u v k (dg ∘ line u v k d y w) (da ∘ line u v k d y w) := by
  have hg (x : Index) (hx : x ≠ u) (t : ℝ) :
      (dg ∘ line u v k d y w) t x = dg d x := by
    simp only [Function.comp_apply,dg,line,corrected_other hx]
  have ha (x : Index) (hx : x ≠ u) (t : ℝ) (i : Index) :
      (da ∘ line u v k d y w) t x i = da d x i := by
    simp only [Function.comp_apply,da,Matrix.of_apply,line,corrected_other hx]
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx i j t
    rw [hg x hx,hg x hx]
  · intro x hx i t
    rw [ha x hx,ha x hx]
  · intro x hx i
    rw [hg x hx]
    have he := h.jet.along_v x hx i
    exact ⟨he,((h.jet.symmetric x).apply v i).trans he⟩
  · intro x hx
    rw [ha x hx,h.tangent x hx]
  · intro t
    have hh : weightG u v v v ≤ 0 := by
      simp [weightG,axisWeight,h.jet.distinct.symm]
    rw [Function.comp_apply,metric_line,h.affine,hy.metric _ _ hh,map_zero,
      ite_eq_right (show weightG u v v v ≠ k by omega)]
    ring
  · intro i j _ hh t
    have he : weightG u v i j ≠ k := ne_of_lt hh
    simp [metric_line,he]
  · intro i hh t
    have he : weightA u v i ≠ k := ne_of_lt hh
    simp [potential_line,he]
  · intro i j _ t
    simp only [Function.comp_apply,metric_line]
    ring
  · intro i _ t
    simp only [Function.comp_apply,potential_line]
    ring

theorem Restricted.graded (h : Restricted u v B p g d)
    (ν : ℝ) (hk : 1 ≤ k) (hy : Through u v 0 y 0) (w : Value) :
    Graded u v k (fun t => source B ν (p,g,line u v k d y w t)) := by
  have hP := (h.path hk hy w).jetPath
  have hL := h.product.weighted h.jet.toNullBlock
  exact ⟨fun i j => hL.metric_source hP ν (potentialL g) i j,
    fun i => hL.potential_source hP (potentialL g) i⟩

theorem Graded.minus {r : ℝ → Value} (h : Graded u v k r) (a : Value) (b : ℝ) :
    Graded u v k (fun t => b • (a - r t)) := by
  constructor
  · intro i j
    simp only [map_smul,map_sub,smul_eq_mul]
    exact ((SourceWeight.const _).sub (h.metric i j)).smul b
  intro i
  simp only [map_smul,map_sub,smul_eq_mul]
  exact ((SourceWeight.const _).sub (h.potential i)).smul b

/-- The derivative of a change to the transverse first jet. The mixed
coefficient of the restricted wave operator is −2 on either leg. -/
def defect (u : Index) (B : GaugeData) (ν : ℝ) (f : Slice → Value) (p : Slice)
    (y : Value) : Value :=
  (1/2:ℝ) • (contract (symbol (p,f p)) (second f p) -
    source B ν (p,f p,corrected u (first f p) y))

theorem defect_zero (u : Index) (B : GaugeData) (ν : ℝ) (f : Slice → Value) (p : Slice) :
    defect u B ν f p 0 = (1/2:ℝ) • (formula B ν).op f p := by
  rw [defect,show corrected u (first f p) 0 = first f p by funext i; simp [corrected]]
  rfl

def forcing (u : Index) (B : GaugeData) (ν : ℝ) (f : Slice → Value)
    (I : Parameters →L[ℝ] Slice) : Source :=
  fun z => defect u B ν f (I z.1) z.2

theorem triangular {I : Parameters →L[ℝ] Slice} {z : Parameters} {f : Slice → Value}
    (h : Restricted u v B (I z) (f (I z)) (first f (I z))) (ν : ℝ) :
    Triangular u v (forcing u B ν f I) z := by
  intro k hk y hy w
  exact (h.graded ν hk hy w).minus (contract (symbol (I z,f (I z))) (second f (I z))) (1/2)

theorem forcing_smooth {I : Parameters →L[ℝ] Slice} {z : Parameters}
    {f : Slice → Value} (hf : ContDiff ℝ ∞ f) (h : (I z,f (I z)) ∈ domain)
    (u : Index) (B : GaugeData) (ν : ℝ) (y : Value) :
    ContDiffAt ℝ ∞ (forcing u B ν f I) (z,y) := by
  have h₀ := hf.contDiffAt (x := I z)
  have hi : ContDiffAt ℝ ∞ (fun s : Parameters × Value => I s.1) (z,y) := by fun_prop
  have hm : ContDiffAt ℝ ∞ (fun p => symbol (p,f p)) (I z) :=
    (symbol_smooth (I z,f (I z)) h).comp (f := fun p => (p,f p)) (I z) (contDiffAt_id.prodMk h₀)
  have hc := (contraction_smooth hm h₀).comp (z,y) hi
  have hd : ContDiffAt ℝ ∞
      (fun s : Parameters × Value => corrected u (first f (I s.1)) s.2) (z,y) := by
    have ht : ContDiffAt ℝ ∞ (fun s : Parameters × Value => first f (I s.1)) (z,y) :=
      (first_smooth h₀).comp (g := first f) (f := fun s : Parameters × Value => I s.1) (z,y) hi
    refine contDiffAt_pi.mpr fun i => ?_
    by_cases he : i = u
    · simp only [he,corrected_self]
      exact (contDiffAt_pi.mp ht u).add contDiffAt_snd
    simp only [corrected_other he]
    exact contDiffAt_pi.mp ht i
  have hj := hi.prodMk ((h₀.comp (z,y) hi).prodMk hd)
  have hs := (source_smooth B ν (I z,f (I z),corrected u (first f (I z)) y) h).comp
    (z,y) hj
  exact (contDiffAt_const (c := (1/2:ℝ))).smul (hc.sub hs)

/-- Solving for all fourteen normal derivatives is reduced to the
constraint equations on the negative and zero weights. No bound for
solutions of the first-jet ODE is assumed. -/
theorem solve_leg {I : Parameters →L[ℝ] Slice} {K : Set Parameters}
    {f : Slice → Value} {ν : ℝ} (hf : ContDiff ℝ ∞ f) (hc : IsCompact K)
    (h : ∀ z ∈ K, Restricted u v B (I z) (f (I z)) (first f (I z)))
    (hl : ∀ z ∈ K, Through u v 0 0 ((formula B ν).op f (I z))) :
    ∃ Y : Parameters → Value, ContDiff ℝ ∞ Y ∧ (∀ x, Y (0,x) = 0) ∧
      (∀ z, Through u v 0 (Y z) 0) ∧
      ∀ z ∈ K, generator Y z = defect u B ν f (I z) (Y z) := by
  let φ : Parameters → Slice × Value := fun z => (I z,f (I z))
  have hφ : Continuous φ := I.continuous.prodMk (hf.continuous.comp I.continuous)
  have hi : K ⊆ φ ⁻¹' domain := fun z hz => (h z hz).jet.unit
  refine solve hc (domain_open.preimage hφ) hi
    (fun z hz => forcing_smooth (I := I) hf hz u B ν)
    (fun z hz => triangular (h z hz) ν) ?_
  intro z hz
  rw [forcing,defect_zero]
  constructor
  · intro i j hh
    rw [map_smul,← (hl z hz).metric i j hh,map_zero,smul_zero]
  intro i hh
  rw [map_smul,← (hl z hz).potential i hh,map_zero,smul_zero]

end Hierarchy

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
