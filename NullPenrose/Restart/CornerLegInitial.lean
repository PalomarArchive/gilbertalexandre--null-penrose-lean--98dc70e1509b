module

public import NullPenrose.Restart.CornerLegTarget

/-!
# Prescribed changes of normal derivative at the corner

The positive weight projection enforces the constrained components
globally without altering the corner data on the region of interest.
A constant translation along each generator then reduces the system
to the zero initial value hierarchy.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Einstein.Hierarchy

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix
open Pulse.Development
open GaugeData (axisWeight)
open Leg (Parameters generator)
open Transverse Reduction Quasilinear Quasilinear.Wave
open RadialChart (Mat Index)

variable {u v : Index} {z : Parameters} {R : Source} {K O : Set Parameters}
variable {x y w : Value} {W : Plane → Value}

/-- Retain the three strictly positive weights, leaving the constrained
slots zero even outside the region where the data are compatible. -/
def positive (u v : Index) : Value →L[ℝ] Value :=
  project u v 1 + project u v 2 + project u v 3

theorem positive_apply (u v : Index) (x : Value) : positive u v x =
    0 + project u v 1 x + project u v 2 x + project u v 3 x := by
  rw [zero_add]
  rfl

theorem through_zero (u v : Index) : Through u v 0 0 0 :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem positive_low (u v : Index) (x : Value) : Through u v 0 (positive u v x) 0 := by
  rw [positive_apply]
  exact (((through_zero u v).add_project x 1 (by decide)).add_project x 2 (by decide)).add_project
    x 3 (by decide)

theorem positive_eq (h : Through u v 0 x 0) : positive u v x = x := by
  rw [positive_apply]
  apply value_ext
  · intro i j
    have hb : weightG u v i j ≤ 3 := by
      unfold weightG
      linarith [axisWeight_hi u v i,axisWeight_hi u v j]
    simp only [map_add,map_zero,metric_project]
    split_ifs <;> first | omega | ring1 | rw [h.metric i j (by omega),map_zero]; ring
  intro i
  have hb : weightA u v i ≤ 3 := by
    unfold weightA
    linarith [axisWeight_hi u v i]
  simp only [map_add,map_zero,potential_project]
  split_ifs <;> first | omega | ring1 | rw [h.potential i (by omega),map_zero]; ring

theorem Through.low_add (hx : Through u v 0 x 0) (hy : Through u v 0 y 0) :
    Through u v 0 (x+y) 0 := by
  constructor
  · intro i j hh
    rw [map_add,hx.metric i j hh,hy.metric i j hh,map_zero,zero_add]
  intro i hh
  rw [map_add,hx.potential i hh,hy.potential i hh,map_zero,zero_add]

theorem Triangular.advance (h : Triangular u v R z) {k : ℤ} (hk : 1 ≤ k)
    (hx : Through u v 0 x 0) (hl : Through u v 0 0 (R (z,x))) (y : Value) :
    Through u v 0 0 (R (z,x + project u v k y)) := by
  have ht := (h k hk x hx y).fixed 1
  simp only [zero_smul,one_smul,add_zero] at ht
  exact ⟨fun i j hi => (hl.metric i j hi).trans (ht.metric i j (by omega)),
    fun i hi => (hl.potential i hi).trans (ht.potential i (by omega))⟩

theorem Triangular.initial (h : Triangular u v R z)
    (hl : Through u v 0 0 (R (z,0))) (x : Value) :
    Through u v 0 0 (R (z,positive u v x)) := by
  rw [positive_apply]
  have h₀ := through_zero u v
  have h₁ := h₀.add_project x 1 (by decide)
  have h₂ := h₁.add_project x 2 (by decide)
  exact h.advance (k := 3) (by decide) h₂ (h.advance (k := 2) (by decide) h₁
    (h.advance (k := 1) (by decide) h₀ hl x) x) x

/-- The positive part of the desired change of normal derivative, held
constant along each generator. -/
def seed (u v : Index) (W : Plane → Value) (z : Parameters) : Value :=
  positive u v (W z.2)

theorem seed_smooth (u v : Index) (hw : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (seed u v W) := (positive u v).contDiff.comp (hw.comp contDiff_snd)

def shifted (u v : Index) (W : Plane → Value) (R : Source) : Source :=
  fun s => R (s.1,seed u v W s.1 + s.2)

theorem Triangular.shifted (h : Triangular u v R z) (W : Plane → Value) :
    Triangular u v (Hierarchy.shifted u v W R) z := by
  intro k hk y hy w
  have he := h k hk (seed u v W z + y) ((positive_low u v _).low_add hy) w
  simp only [Hierarchy.shifted,← add_assoc]
  exact he

theorem shifted_smooth (u v : Index) (hw : ContDiff ℝ ∞ W)
    (hr : ∀ y, ContDiffAt ℝ ∞ R (z,y)) (x : Value) :
    ContDiffAt ℝ ∞ (shifted u v W R) (z,x) := by
  have hs := seed_smooth u v hw
  exact (hr (seed u v W z + x)).comp (z,x)
    ((contDiff_fst.prodMk ((hs.comp contDiff_fst).add contDiff_snd)).contDiffAt)

theorem initial_solution (hc : IsCompact K) (ho : IsOpen O) (hi : K ⊆ O)
    (hr : ∀ z ∈ O, ∀ y, ContDiffAt ℝ ∞ R (z,y))
    (ht : ∀ z ∈ K, Triangular u v R z)
    (hl : ∀ z ∈ K, Through u v 0 0 (R (z,0)))
    (hw : ContDiff ℝ ∞ W) (hW : ∀ x, (0,x) ∈ K → Through u v 0 (W x) 0) :
    ∃ Y : Parameters → Value, ContDiff ℝ ∞ Y ∧
      (∀ x, (0,x) ∈ K → Y (0,x) = W x) ∧
      (∀ z, Through u v 0 (Y z) 0) ∧ ∀ z ∈ K, generator Y z = R (z,Y z) := by
  have hi0 (s) (hs : s ∈ K) : Through u v 0 0 (shifted u v W R (s,0)) := by
    rw [shifted,add_zero]
    exact (ht s hs).initial (hl s hs) (W s.2)
  obtain ⟨Y,hY,h₀,hb,he⟩ := solve hc ho hi (fun s hs => shifted_smooth u v hw (hr s hs))
    (fun s hs => (ht s hs).shifted W) hi0
  have hs := seed_smooth u v hw
  refine ⟨seed u v W + Y,hs.add hY,?_,fun s => (positive_low u v _).low_add (hb s),?_⟩
  · intro x hx
    rw [Pi.add_apply,h₀,add_zero]
    exact positive_eq (hW x hx)
  intro s hk
  have hd : generator (seed u v W) s = 0 := by simp [generator,seed]
  rw [Leg.generator_add hs hY,hd,zero_add]
  exact he s hk

variable {B : GaugeData} {ν : ℝ} {f : Slice → Value} {Ω : Set Coord}

/-- A solution of the projected hierarchy with a prescribed compatible
initial change of transverse derivative. -/
structure CorrectionWith (u v : Index) (B : GaugeData) (ν : ℝ) (f : Slice → Value)
    (I : Parameters →L[ℝ] Slice) (Y : Parameters → Value) (K : Set Parameters)
    (W : Plane → Value) : Prop where
  smooth : ContDiff ℝ ∞ Y
  corner : ∀ x, (0,x) ∈ K → Y (0,x) = W x
  low : ∀ z ∈ K, Through u v 0 (Y z) 0
  equation : ∀ z ∈ K, generator Y z = defect u B ν f (I z) (Y z)

theorem Target.solve_with_corner (h : Target u v B ν f Ω) (hf : ContDiff ℝ ∞ f)
    {I : Parameters →L[ℝ] Slice} (hc : IsCompact K) (hi : ∀ z ∈ K, toChart (I z) ∈ Ω)
    (hw : ContDiff ℝ ∞ W) (hl : ∀ x, (0,x) ∈ K → Through u v 0 (W x) 0) :
    ∃ Y, CorrectionWith u v B ν f I Y K W := by
  let φ : Parameters → Slice × Value := fun z => (I z,f (I z))
  have hφ : Continuous φ := I.continuous.prodMk (hf.continuous.comp I.continuous)
  have hK : K ⊆ φ ⁻¹' domain := fun z hz => (h.restricted hf (hi z hz)).jet.unit
  have h₀ (z) (hz : z ∈ K) : Through u v 0 0 (forcing u B ν f I (z,0)) := by
    have hm := h.low hf (hi z hz)
    rw [forcing,defect_zero]
    constructor
    · intro i j hh
      rw [map_smul,← hm.metric i j hh,map_zero,smul_zero]
    intro i hh
    rw [map_smul,← hm.potential i hh,map_zero,smul_zero]
  obtain ⟨Y,hy,hc₀,hb,he⟩ := initial_solution hc (domain_open.preimage hφ) hK
    (fun z hz => forcing_smooth (I := I) hf hz u B ν)
    (fun z hz => triangular (h.restricted hf (hi z hz)) ν) h₀ hw hl
  exact ⟨Y,hy,hc₀,fun z _ => hb z,he⟩

/-- The derivative on the other leg fixes the transverse derivative at
the common section. -/
def initialCorrection (u : Index) (f g : Slice → Value) (x : Plane) : Value :=
  first g (0,0,x) u - first f (0,0,x) u

theorem initialCorrection_smooth {g : Slice → Value} (u : Index)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (initialCorrection u f g) := by
  have hc : ContDiff ℝ ∞ (fun x : Plane => ((0:ℝ),(0:ℝ),x)) := by fun_prop
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  exact ((contDiffAt_pi.mp (first_smooth (hg.contDiffAt (x := (0,0,x)))) u).comp x
    hc.contDiffAt).sub ((contDiffAt_pi.mp (first_smooth (hf.contDiffAt (x := (0,0,x)))) u).comp x
    hc.contDiffAt)

theorem initialCorrection_low {g : Slice → Value} {x : Plane}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hl : GaugeData.Leg.BlockJet v u (metric g (toChart (0,0,x)))
      (pdM (metric g) (toChart (0,0,x))))
    (ha : pdM (metric f) (toChart (0,0,x)) u v v = 0)
    (hw : ∀ r ∈ GaugeData.Leg.screen u v, pdM (metric f) (toChart (0,0,x)) u v r = 0)
    (he : pdA (potential f) (toChart (0,0,x)) v u -
        pdA (potential g) (toChart (0,0,x)) u v =
      GaugeData.Leg.electric u v (pdA (potential f) (toChart (0,0,x)))) :
    Through u v 0 (initialCorrection u f g x) 0 := by
  have hm (r : Index) (hr : r ≠ u) : entry v r (initialCorrection u f g x) = 0 := by
    have hp : pdM (metric f) (toChart (0,0,x)) u v r = 0 := by
      by_cases hrv : r = v
      · rwa [hrv]
      exact hw r (GaugeData.Leg.mem_screen.mpr ⟨hr,hrv⟩)
    have h₁ := hl.along_u u hl.distinct.symm r
    rw [metric_first hf] at hp
    rw [metric_first hg] at h₁
    rw [initialCorrection,map_sub]
    exact sub_eq_zero.mpr (h₁.trans hp.symm)
  constructor
  · intro i j hij
    rw [map_zero]
    rcases low_slot hij with ⟨hiv,hj⟩|⟨hjv,hi⟩
    · rw [hiv]; exact hm j hj
    rw [hjv]
    exact ((metric_symm (initialCorrection u f g x)).apply v i).trans (hm i hi)
  intro i hi
  have hv : i = v := GaugeData.axisWeight_neg (u := u) (by unfold weightA at hi;omega)
  rw [hv,initialCorrection,map_sub,map_zero,sub_eq_zero]
  rw [GaugeData.Leg.electric,potential_first hf,potential_first hg] at he
  exact sub_right_injective he

theorem CorrectionWith.corrected_corner {I : Parameters →L[ℝ] Slice}
    {Y : Parameters → Value} {g : Slice → Value}
    (h : CorrectionWith u v B ν f I Y K (initialCorrection u f g))
    {x : Plane} (hx : (0,x) ∈ K) :
    first f (0,0,x) u + Y (0,x) = first g (0,0,x) u := by
  rw [h.corner x hx,initialCorrection]
  abel

end NullPenrose.Characteristic.Goursat.Chart.Einstein.Hierarchy
