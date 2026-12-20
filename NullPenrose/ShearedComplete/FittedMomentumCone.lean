module

public import NullPenrose.ShearedComplete.MomentumFields

/-!
# Theorem 8 from sheared one-break data and the fitting equations

The coframe and the physical fields determine both sides of the energy identity.
The prescribed end is the appended round end. No alignment of the shear eigendirections
with the comparison field is imposed. The graph can move across the sky.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame

/-- A graph coframe with admissible physical fields, nonnegative initial pressure and
a fitted comparison triple. -/
structure FittedMomentumCone extends GraphCoframe where
  fields : Fields
  data : fields.Admissible toGraphCoframe
  p : V3 → ℝ
  hp : ∀ x : V3, x ⬝ᵥ x = 1 → 0 ≤ p x
  hpc : Continuous fun ω : ℝ × ℝ => p (nVec ω.1 ω.2)
  ζ : ℂ
  fit_mean : (∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb) =
    ∫ ω, (ray ω).X.u ∂skyProb
  fit_plus : ∀ ω, (ray ω).ζr = ζ

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

def p0 (ω : ℝ × ℝ) : ℝ := K.p (nVec ω.1 ω.2)

def Cflat (ω : ℝ × ℝ) : ℝ := K.fields.flatRay K.toGraphCoframe ω

def Cm (ω : ℝ × ℝ) : ℝ := K.fields.currentRay K.toGraphCoframe ω

/-- Area radius of the initial cut. -/
def aC : ℝ := Real.sqrt (∫ ω, (K.ray ω).X.r 0 ^ 2 ∂skyProb)

/-- Twice the energy from the physical connection and matter. -/
def Estar2 : ℝ := ∫ ω, ((K.ray ω).X.u + (K.ray ω).X.r 0 ^ 2 * K.p0 ω + K.Cflat ω) ∂skyProb

/-- The sky density on the right of the squares identity. -/
def density (ω : ℝ × ℝ) : ℝ :=
  (K.ray ω).X.r 0 ^ 2 * K.p0 ω + K.Cm ω +
    ((K.ray ω).dir.QzMu + (K.ray ω).PicBulk + (K.ray ω).dir.MatSq) +
    Complex.normSq (minus (K.ray ω).M) / (K.ray ω).dir.Lc

lemma hp0 (ω : ℝ × ℝ) : 0 ≤ K.p0 ω := K.hp _ (nVec_dot_self _ _)

lemma hplus (ω : ℝ × ℝ) : plus (K.ray ω).H = plus (Hframe K.b ω.1 ω.2) := by
  rw [(K.aligned ω).hH, plus_Hadapt]

lemma hdet (ω : ℝ × ℝ) : (K.ray ω).H.det = detS K.b ω.1 ω.2 := by
  rw [(K.aligned ω).hH, det_Hadapt]

lemma int_p0 : Integrable (fun ω => (K.ray ω).X.r 0 ^ 2 * K.p0 ω) skyProb :=
  integrable_skyProb (((K.ri_continuous.pow 2).mul K.hpc).continuousOn)

lemma int_ri : Integrable (fun ω => (K.ray ω).X.r 0 ^ 2) skyProb :=
  integrable_skyProb ((K.ri_continuous.pow 2).continuousOn)

lemma int_Cflat : Integrable K.Cflat skyProb := K.data.flat_integral_integrable

lemma int_Cmix : Integrable (fun ω => K.Cm ω - (K.ray ω).Xi - (K.ray ω).lin) skyProb :=
  K.data.mixed_integrable

lemma int_density : Integrable K.density skyProb :=
  int_integrand_of K.ha K.hb K.hsub (fun ω => (K.aligned ω).ha)
    (fun ω => (K.aligned ω).hd) K.hplus K.hdet K.fit_plus K.u_continuous.continuousOn
    K.int_p0 K.int_ri K.int_Cmix

/-- Solve the full comparison for this datum. Every radial and angular pairing is
derived, as is all of the integrability required in the conclusion. -/
def toSolved : NonzeroImpactFull.SolvedNonzeroImpactCone where
  a := K.a
  ha := K.ha
  b := K.b
  hb := K.hb
  htan := K.htan
  hsub := K.hsub
  ζ := K.ζ
  ray := K.ray
  hra ω := (K.aligned ω).ha
  hrd ω := (K.aligned ω).hd
  hplus := K.hplus
  hdet := K.hdet
  fit_mean := K.fit_mean
  fit_plus := K.fit_plus
  hu := K.u_continuous.continuousOn
  p0 := K.p0
  hp0 := K.hp0
  Cm := K.Cm
  hCm := K.data.currentRay_nonneg
  Cflat := K.Cflat
  transport := K.data.transport
  int_p0 := K.int_p0
  int_ri := K.int_ri
  int_Cflat := K.int_Cflat
  int_Cmix := K.int_Cmix
  int_integrand := K.int_density

/-- Theorem 8 for an arbitrary rotating one-break coframe with appended round end. -/
theorem squares : K.Estar2 - K.aC =
    (K.a - K.aC) ^ 2 / (2 * K.a) + K.a / 2 * Complex.normSq K.ζ +
      ∫ ω, K.density ω ∂skyProb := K.toSolved.squares

theorem energy_ge : K.aC ≤ K.Estar2 := K.toSolved.energy_ge

theorem rigidity (heq : K.Estar2 = K.aC) : K.a = K.aC ∧ K.ζ = 0 :=
  K.toSolved.rigidity heq

theorem strict_of_shift (hζ : K.ζ ≠ 0) : K.aC < K.Estar2 :=
  lt_of_le_of_ne K.energy_ge fun h => hζ (K.rigidity h.symm).2

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
