module

public import NullPenrose.Restart.PulseStereographic
public import NullPenrose.Restart.PulseEquations

/-!
# Assembling the spacetime components and their coordinate derivatives
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

namespace Stereo

open Component

/-- The non-angular slots encode affine Gaussian null coordinates. -/
def slots (l b c e f h : ℝ) : Mat :=
  !![l,-1,b,c;-1,0,0,0;b,0,e,f;c,0,f,h]

abbrev Components := Matrix Index Index Component

def covariant (l b c e f h : Component) : Components :=
  !![l,constant (-1),b,c;
    constant (-1),constant 0,constant 0,constant 0;
    b,constant 0,e,f;
    c,constant 0,f,h]

def skew (u v w y z : Component) : Components :=
  !![constant 0,u,v,w;-u,constant 0,y,z;
    -v,-y,constant 0,constant 0;-w,-z,constant 0,constant 0]

def ev (M : Components) (p : Coord) : Mat := M.map fun C => C.f p

def value (M : Components) : Mat := M.map Component.v
def first (M : Components) (i : Index) : Mat := M.map fun C => C.d i
def second (M : Components) (i j : Index) : Mat := M.map fun C => C.dd i j

def Accurate (M : Components) (p : Coord) : Prop := ∀ j k, (M j k).Valid p

theorem Accurate.smooth {M : Components} {p : Coord} (h : Accurate M p) :
    matrixSmooth (ev M) := fun i j => (h i j).smooth

theorem Accurate.val {M : Components} {p : Coord} (h : Accurate M p) :
    ev M p = value M := by
  ext i j
  exact (h i j).value

theorem Accurate.d {M : Components} {p : Coord} (h : Accurate M p) :
    pdM (ev M) p = first M := by
  funext i
  ext j k
  exact (h j k).first i

theorem Accurate.jet {M : Components} {p : Coord} (h : Accurate M p) :
    metricJet (ev M) p = ⟨value M,first M,second M⟩ := by
  unfold metricJet
  rw [h.val,h.d]
  congr 1
  funext i j
  ext k l
  exact (h k l).second i j

theorem accurate_covariant {p : Coord} {l b c e f h : Component}
    (hl : l.Valid p) (hb : b.Valid p) (hc : c.Valid p) (he : e.Valid p) (hf : f.Valid p)
    (hh : h.Valid p) : Accurate (covariant l b c e f h) p := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [covariant,hl,hb,hc,he,hf,hh,valid_const]

theorem accurate_skew {p : Coord} {u v w y z : Component}
    (hu : u.Valid p) (hv : v.Valid p) (hw : w.Valid p) (hy : y.Valid p)
    (hz : z.Valid p) : Accurate (skew u v w y z) p := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [skew,hu,hv,hw,hy,hz,hu.neg,hv.neg,hw.neg,hy.neg,hz.neg,valid_const]


@[simp] theorem covariant_value (l b c e f h : Component) :
    value (covariant l b c e f h) = slots l.v b.v c.v e.v f.v h.v := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

@[simp] theorem covariant_first (l b c e f h : Component) (i : Index) :
    first (covariant l b c e f h) i =
      Coefficients.tensor (l.d i) (b.d i) (c.d i) (e.d i) (f.d i) (h.d i) := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

@[simp] theorem covariant_second (l b c e f h : Component) (i j : Index) :
    second (covariant l b c e f h) i j =
      Coefficients.tensor (l.dd i j) (b.dd i j) (c.dd i j)
        (e.dd i j) (f.dd i j) (h.dd i j) := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

@[simp] theorem skew_value (u v w y z : Component) :
    value (skew u v w y z) = Coefficients.form u.v v.v w.v y.v z.v := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

@[simp] theorem skew_first (u v w y z : Component) (i : Index) :
    first (skew u v w y z) i =
      Coefficients.form (u.d i) (v.d i) (w.d i) (y.d i) (z.d i) := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

theorem ev_covariant (l b c e f h : Component) (p : Coord) :
    ev (covariant l b c e f h) p =
      slots (l.f p) (b.f p) (c.f p) (e.f p) (f.f p) (h.f p) := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

theorem ev_skew (u v w y z : Component) (p : Coord) :
    ev (skew u v w y z) p =
      Coefficients.form (u.f p) (v.f p) (w.f p) (y.f p) (z.f p) := by
  ext r s
  fin_cases r <;> fin_cases s <;> rfl


/-- The smooth collar is quadratic in the transverse coordinate. -/
def poly (a b c : Component) := a + n * (b + n * c)

theorem valid_poly {s : ℝ} {a b c : Component}
    (ha : a.Valid (o s)) (hb : b.Valid (o s)) (hc : c.Valid (o s)) :
    (poly a b c).Valid (o s) :=
  ha.add ((valid_n s).mul (hb.add ((valid_n s).mul hc)))

@[simp] theorem poly_v (a b c : Component) : (poly a b c).v = a.v := by
  simp [poly,n]

@[simp] theorem poly_d (a b c : Component) (i : Index) :
    (poly a b c).d i = a.d i + unit 1 i * b.v := by
  simp [poly,n]

@[simp] theorem poly_dd (a b c : Component) (i j : Index) :
    (poly a b c).dd i j =
      a.dd i j + (unit 1 j * (b.d i + unit 1 i * c.v) +
        unit 1 i * (b.d j + unit 1 j * c.v)) := by
  simp [poly,n]

theorem poly_f (a b c : Component) (p : Coord) :
    (poly a b c).f p = a.f p + p 1 * (b.f p + p 1 * c.f p) := rfl

end Stereo

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
