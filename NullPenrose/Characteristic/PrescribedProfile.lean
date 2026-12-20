module

public import NullPenrose.Characteristic.PrescribedReading
public import NullPenrose.ShearedComplete.AffineSharpness

/-!
# Smooth spacetime for the sharpness family

The affine profiles have a pole at negative radius. Continue the
radius positively outside the compact sheet, preserving the full
smooth germ and hence the Einstein tensor on the sheet.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

open Horizon Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open FiniteInequality
open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner
open scoped ContDiff

namespace AffineSphere.Profile

variable (P : Profile)

lemma u_smooth : ContDiff ℝ ∞ P.family.u := by
  change ContDiff ℝ ∞ (fun x : V3 => P.δ * (1 + P.ε * x 2)^2)
  fun_prop

lemma r_smooth : ContDiff ℝ ∞ P.family.r := contDiff_fst.add (P.u_smooth.comp contDiff_snd)

lemma adjusted_inf :
    ∃ t : Base → ℝ, ContDiff ℝ ∞ t ∧ (∀ z, 0 < r7 P.δ P.ε (t z) (z.2 2)) ∧
      (∀ z ∈ tube P.S.T, t =ᶠ[𝓝 z] Prod.fst) := by
  have hn : (tube P.S.T).Nonempty := ⟨(0,nVec 0 0),nVec_dot_self _ _,le_rfl,P.time.le⟩
  obtain ⟨g,hg,hgpos,he⟩ := positive_near (compact_tube P.S.time.continuous) hn
    P.r_smooth (fun z hz => P.family.rpos hz.1 hz.2.1)
  refine ⟨fun z => g z - P.family.u z.2,hg.sub (P.u_smooth.comp contDiff_snd),?_,?_⟩
  · intro z
    change 0 < g z - P.family.u z.2 + P.family.u z.2
    simpa using hgpos z
  intro z hz
  filter_upwards [he z hz] with y hy
  rw [hy,Family.r,add_sub_cancel_right]

def clock := P.adjusted_inf.choose

lemma clock_smooth : ContDiff ℝ ∞ P.clock := P.adjusted_inf.choose_spec.1
lemma clock_germ {z : Base} (hz : z ∈ tube P.S.T) : P.clock =ᶠ[𝓝 z] P.t :=
  (P.adjusted_inf.choose_spec.2.2 z hz).trans (P.germ hz).symm
lemma clock_ne (z : Base) : r7 P.δ P.ε (P.clock z) (z.2 2) ≠ 0 :=
  (P.adjusted_inf.choose_spec.2.1 z).ne'
lemma clock_ne' (z : Base) : P.clock z / P.δ + (1 + P.ε * z.2 2)^2 ≠ 0 :=
  r6_ne_of P.scale (P.clock_ne z)

def extension (ν : ℝ) : Prescribed where
  S := P.S
  W z := wx7 P.δ P.ε (P.clock z) (z.2 2) • axis
  p z := p7 ν P.δ P.ε (P.clock z) (z.2 2)
  cut := contDiff_const
  screen := (P.r_smooth.pow 2).smul contDiff_const
  connection := by
    have ht := P.clock_smooth
    have hd := P.scale.ne'
    have hh := P.clock_ne'
    unfold wx7 wx6 Zx6 dlogr6
    fun_prop (disch := intro z; first | exact pow_ne_zero _ (hh z) | exact hh z)
  pressure := by
    have ht := P.clock_smooth
    have hd := P.scale.ne'
    have hh := P.clock_ne'
    have hk := P.clock_ne
    unfold p7 p6 P6 r6 divw6 divZ6 lap6 Zsq6 Zx6 r7
    fun_prop (disch := intro z; first | exact hh z | exact pow_ne_zero _ (hh z) |
      exact pow_ne_zero _ (hk z))

def prescription (ν : ℝ) : Prescription (P.extension ν).chart ν where
  W := P.W
  p := P.p ν
  e := 0
  connection := P.W_smooth
  density := continuous_const
  matchW z hz := by
    change (P.extension ν).metric.torsion z = _
    rw [(P.extension ν).torsion]
    simp only [Prescribed.w,extension,(P.clock_germ hz).eq_of_nhds,W]
  dominant := P.dominant
  matchP z hz := by
    refine ((P.extension ν).pressure_eq hz (P.S.convergence P.dominant)).trans ?_
    simp only [extension,(P.clock_germ hz).eq_of_nhds,p]
  cross := P.cross ν
  initial x hx := (P.initial ν hx).ge

end AffineSphere.Profile

end

end NullPenrose.ShearedFit
