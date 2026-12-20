module

public import NullPenrose.Restart.CompanionAreaEquation

/-!
# Electric and magnetic fields on the second leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff


open GaugeData.Leg

namespace Companion


variable {f g : Scalar}

lemma partial_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Index) (q : Coord) :
    pd i (fun y => f y + g y) q = pd i f q + pd i g q :=
  ((pd_spec hf q i).fun_add (pd_spec hg q i)).deriv

lemma partial_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Index) (q : Coord) :
    pd i (fun y => f y - g y) q = pd i f q - pd i g q :=
  ((pd_spec hf q i).fun_sub (pd_spec hg q i)).deriv

lemma partial_density {a b : Scalar} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hs : Static g)
    (he : ∀ z, a z * b z = g z + primitive f z) (q : Coord) :
    a q * pd 1 b q + pd 1 a q * b q = f q := by
  rw [add_comm,← Fields.pd_product ha hb,(funext he : (fun z => a z * b z) = _),
    partial_add hg (primitive_smooth hf),hs.zero 1 (Or.inr rfl),fundamental hf,zero_add]

namespace Seed
variable (C : Seed)

/-- Electric flux on the initial cut of the second leg. -/
def flux₀ (q : Coord) := -(C.s q * C.P q)

def electricSource (q : Coord) := pd 2 C.t q + pd 3 C.z q

def electric (q : Coord) := (C.flux₀ q + primitive C.electricSource q) / C.area q

def A (q : Coord) := C.a q + primitive C.t q
def B (q : Coord) := C.b q + primitive C.z q

def magnetic (q : Coord) := pd 2 C.B q - pd 3 C.A q

def readings : Readings := ⟨C.electric,C.magnetic,C.t,C.z⟩

lemma smooth_flux₀ : ContDiff ℝ ∞ C.flux₀ := (C.hs.mul C.hP).neg

lemma static_flux₀ : Static C.flux₀ := fun p q h k => by
  simp only [flux₀,C.ss p q h k,C.sP p q h k]

lemma smooth_electricSource : ContDiff ℝ ∞ C.electricSource :=
  (pd_smooth C.t_smooth 2).add (pd_smooth C.z_smooth 3)

lemma smooth_electric : ContDiff ℝ ∞ C.electric :=
  (C.smooth_flux₀.add (primitive_smooth C.smooth_electricSource)).div
    C.area_smooth fun _ => (C.area_pos _).ne'

lemma smooth_A : ContDiff ℝ ∞ C.A := C.ha.add (primitive_smooth C.t_smooth)
lemma smooth_B : ContDiff ℝ ∞ C.B := C.hb.add (primitive_smooth C.z_smooth)
lemma smooth_magnetic : ContDiff ℝ ∞ C.magnetic :=
  (pd_smooth C.smooth_B 2).sub (pd_smooth C.smooth_A 3)

lemma electric_start {p : Coord} (hp : p 1 = 0) : C.electric p = -C.P p := by
  rw [electric,primitive_start _ hp,add_zero,(C.start hp).1,flux₀]
  have := (C.pos p).ne'
  field_simp

lemma gauss (q : Coord) :
    C.area q * pd 1 C.electric q + pd 1 C.area q * C.electric q = pd 2 C.t q + pd 3 C.z q :=
  partial_density C.area_smooth C.smooth_electric C.smooth_electricSource C.smooth_flux₀
    C.static_flux₀ (fun y => mul_div_cancel₀ _ (C.area_pos y).ne') q

lemma transport_A (q : Coord) : pd 1 C.A q = C.t q := by
  unfold A
  rw [partial_add C.ha (primitive_smooth C.t_smooth),C.sa.zero 1 (Or.inr rfl),
    fundamental C.t_smooth,zero_add]

lemma transport_B (q : Coord) : pd 1 C.B q = C.z q := by
  unfold B
  rw [partial_add C.hb (primitive_smooth C.z_smooth),C.sb.zero 1 (Or.inr rfl),
    fundamental C.z_smooth,zero_add]

end Seed
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
