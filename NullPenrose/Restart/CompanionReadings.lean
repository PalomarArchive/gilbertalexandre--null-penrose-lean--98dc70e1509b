module

public import NullPenrose.Restart.CompanionMetric

/-!
# Reading the electromagnetic constraint from a potential
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion


abbrev Form := Coord → Coord

def radiation (a : Form) (q : Coord) : Data.Radiation where
  P := exterior a q 1 0
  B := exterior a q 2 3
  t := exterior a q 1 2
  z := exterior a q 1 3
  n := exterior a q 0 2
  m := exterior a q 0 3

lemma radiation_eq (a : Form) (q : Coord) : exterior a q = (radiation a q).form := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [radiation,Data.Radiation.form,exterior]

lemma tangent {i : Index} {p : Coord} (hi : i ≠ 0) (hp : p 0 = 0)
    {f g : Scalar} (he : ∀ z, z 0 = 0 → f z = g z) :
    pd i f p = pd i g p := by
  unfold pd
  congr 1
  funext t
  exact he _ (by rw [update_of_ne hi.symm,hp])

lemma negative {i : Index} {f : Scalar} {p : Coord} :
    pd i (fun z => -f z) p = -pd i f p := by simp [pd]

lemma pd_skew (a : Form) (p : Coord) (i j k : Index) :
    pdM (exterior a) p i j k =
      -pd i (fun z => exterior a z k j) p := by
  rw [← negative]
  simp only [pdM,Matrix.of_apply,exterior,neg_sub]

structure Readings where
  P : Scalar
  B : Scalar
  t : Scalar
  z : Scalar

namespace Readings

def Matches (F : Readings) (a : Form) : Prop :=
  ∀ p : Coord, p 0 = 0 →
    exterior a p 1 0 = F.P p ∧ exterior a p 2 3 = F.B p ∧
    exterior a p 1 2 = F.t p ∧ exterior a p 1 3 = F.z p

def imposed (F : Readings) (q : Coord) : Data.Radiation :=
  ⟨F.P q,F.B q,F.t q,F.z q,0,0⟩

theorem constraints (F : Readings) (A : Screen) (a : Form) {p : Coord} {ν : ℝ}
    (hp : p 0 = 0) (hs : A.s p ≠ 0) (hf : F.Matches a)
    (L : (A.data p).Laws (F.imposed p) ν (pd 1 F.P p) (pd 2 F.t p) (pd 3 F.z p)) :
    Constraints 0 1 A.metric a ν p := by
  apply (A.data p).constraints hs (A.hess p) A.smooth (A.jet hp) (radiation_eq a p)
    (Pe := pd 1 F.P p) (tx := pd 2 F.t p) (zy := pd 3 F.z p)
  · have he : (fun z => exterior a z 1 1) = fun _ => 0 := by funext z; simp [exterior]
    rw [pdM,Matrix.of_apply,he,deriv_const]
  · rw [pd_skew,tangent (g := F.P) (by decide) hp (fun z hz => (hf z hz).1)]
  · rw [pd_skew,tangent (g := F.t) (by decide) hp (fun z hz => (hf z hz).2.2.1)]
  · rw [pd_skew,tangent (g := F.z) (by decide) hp (fun z hz => (hf z hz).2.2.2)]
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hf p hp
    constructor
    all_goals simp only [radiation,h₁,h₂,h₃,h₄]
    · exact L.focus
    · exact L.electric
    · exact L.mixed₂
    · exact L.mixed₃
    · exact L.cross

end Readings
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
