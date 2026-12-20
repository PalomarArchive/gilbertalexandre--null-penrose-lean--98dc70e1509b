module

public import NullPenrose.Uniformization.BondiRoundEnd
public import NullPenrose.Uniformization.SobolevRound

/-!
# The Reissner–Nordström luminosity end

The radial electric energy density gives a nonzero incoming moment
whenever the charge is nonzero. Every luminosity cut is furnished
with a finite sheet between the initial horizon and the cut. The
invariant bound and Bondi–Sachs charge identification apply directly.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

namespace ReissnerNordstrom

open Round

variable {a q r : ℝ}

def mass (a q : ℝ) := (a + q^2/a) / 2

def z (a q r : ℝ) := 2 * mass a q - q^2 / r

/-- Continuous extension below the initial horizon. -/
def source (a q r : ℝ) := q^2 / (max r a)^4

lemma source_value (h : a ≤ r) : source a q r = q^2 / r^4 := by
  rw [source, max_eq_left h]

lemma source_positive (ha : 0 < a) (hq : q ≠ 0) (r : ℝ) : 0 < source a q r := by
  unfold source
  positivity

lemma initial : z a q a = a := by
  unfold z mass
  ring

lemma derivative (ha : 0 < a) (r : ℝ) (hr : r ∈ Ici a) :
    HasDerivAt (z a q) (r^2 * source a q r) r := by
  have hp := ha.trans_le hr
  rw [source_value hr]
  have hd := (((hasDerivAt_id' r).inv hp.ne').const_mul (q^2)).const_sub (2*mass a q)
  simp only [div_eq_mul_inv, Pi.inv_apply] at hd ⊢
  apply hd.congr_deriv
  field_simp

lemma energy_identity (ha : 0 < a) (hr : a ≤ r) :
    q^2 * r ^ (-2:ℝ) = r^2 * source a q r := by
  have hp := ha.trans_le hr
  rw [source_value hr, Real.rpow_neg hp.le, Real.rpow_two]
  field_simp

lemma profile (ha : 0 < a) (q : ℝ) : Profile a (z a q) (source a q) := by
  have hi := integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) ha
  refine ⟨ha, ?_, ?_, initial, derivative ha, ?_⟩
  · exact continuous_const.div ((continuous_id.max continuous_const).pow 4)
      (fun r => pow_ne_zero 4 (ha.trans_le (le_max_right r a)).ne')
  · intro r _
    unfold source
    positivity
  · exact IntegrableOn.congr_fun (hi.const_mul (q^2))
      (fun _ hr => energy_identity ha (le_of_lt hr)) measurableSet_Ioi

lemma integrated_source (ha : 0 < a) (q : ℝ) :
    ∫ r in Ioi a, r^2 * source a q r = q^2 / a := by
  have he : ∀ r ∈ Ioi a, r^2 * source a q r = q^2 * r ^ (-2:ℝ) :=
    fun _ hr => (energy_identity ha (le_of_lt hr)).symm
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

lemma limit (a q : ℝ) : Tendsto (z a q) atTop (𝓝 (2 * mass a q)) := by
  simpa using! (tendsto_const_nhds (x := 2 * mass a q)).sub
    (tendsto_const_nhds (x := q^2) |>.div_atTop tendsto_id)

lemma strict (ha : 0 < a) (hq : q ≠ 0) : a/2 < mass a q := by
  unfold mass
  linarith [div_pos (sq_pos_of_ne_zero hq) ha]

open Sobolev (alpha scale bondiGradient)

variable (p : Sobolev.Index)

def data (p : Sobolev.Index) (a q : ℝ) : @Evolution (alpha p) (scale p) :=
  @endData (alpha p) (scale p) (bondiGradient p) (z a q) (source a q)

def coordinates (p : Sobolev.Index) (a q : ℝ) : @SachsData (alpha p) (scale p) :=
  @sachs (alpha p) (scale p) (z a q)

theorem solves_end (ha : 0 < a) : @Evolution.Solves (alpha p) (scale p) (data p a q) a := by
  let s := scale p
  exact (profile ha q).evolution (bondiGradient p)
    (Ambient.weak_curvature_round (classical_sobolev p))

theorem finite_sheets (ha : 0 < a) :
    @Evolution.TerminalSheets (alpha p) (scale p) (data p a q) (fun _ => a) := by
  let s := scale p
  exact (profile ha q).terminal_sheets (bondiGradient p)

theorem sachs_chart (ha : 0 < a) :
    @SachsData.Chart (alpha p) (scale p) (coordinates p a q) (data p a q) a := by
  let s := scale p
  exact chart (bondiGradient p) ha

theorem energy_dipole (a q : ℝ) :
    @Evolution.energy (alpha p) (scale p) (data p a q) = mass a q ∧
      @Evolution.dipole (alpha p) (scale p) (data p a q) = 0 := by
  let s := scale p
  exact energies (bondiGradient p) (limit a q)

theorem invariant_bound (ha : 0 < a) (q : ℝ) :
    Real.sqrt (‖@Evolution.dipole (alpha p) (scale p) (data p a q)‖^2 + a^2/4) ≤
      @Evolution.energy (alpha p) (scale p) (data p a q) := by
  let s := scale p
  exact (solves_end p ha).bondi_bound (finite_sheets p ha)

theorem translation_moments (ha : 0 < a) (q : ℝ) :
    Tendsto (@SachsData.moments (alpha p) (scale p) (coordinates p a q)) atTop (𝓝 (mass a q, 0)) := by
  let s := scale p
  have h := (sachs_chart p (q := q) ha).identification (solves_end p ha)
  rwa [(energy_dipole p a q).1, (energy_dipole p a q).2] at h

theorem invariant_equality (ha : 0 < a) :
    @Evolution.energy (alpha p) (scale p) (data p a q) =
      Real.sqrt (‖@Evolution.dipole (alpha p) (scale p) (data p a q)‖^2 + a^2/4) ↔ q = 0 := by
  rw [(energy_dipole p a q).1, (energy_dipole p a q).2, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add, show a^2 / 4 = (a / 2)^2 by ring, Real.sqrt_sq (by positivity)]
  constructor
  · intro he
    by_contra hq
    exact (strict ha hq).ne' he
  · rintro rfl
    simp [mass]

theorem mass_aspect (ha : 0 < a) (q : ℝ) :
    Avg (fun _ => mass a q) (@Evolution.energy (alpha p) (scale p) (data p a q)) ∧
    Avg (fun x : Sph => mass a q • (x:Fit.E3))
      (@Evolution.dipole (alpha p) (scale p) (data p a q)) := by
  let s := scale p
  exact (sachs_chart p ha).mass_aspect (solves_end p ha)
    (integrable_const _) (mass_limit (limit a q))

include p in
theorem all_weights (ha : 0 < a) (q τ : ℝ) :
    ∃ Y : LuminosityEnd, Tendsto Y.En atTop (𝓝 (mass a q)) ∧ Tendsto Y.Dv atTop (𝓝 0) ∧
      ∀ᶠ r in atTop, IsCharge (fun _ => 1) (fun x => (x:Fit.E3))
        ((cut (z a q r)).aspect r τ) (Y.En r, Y.Dv r) := by
  let s := scale p
  obtain ⟨K, _, b, Y, _, _, hQ, hw, hE, hD⟩ := (solves_end p (q := q) ha).luminosity_end τ
  rw [(energy_dipole p a q).1] at hE
  rw [(energy_dipole p a q).2] at hD
  refine ⟨Y, hE, hD, ?_⟩
  filter_upwards [hw] with r hr
  have hb : b r = 0 := norm_le_zero_iff.mp (by simpa [data, Evolution.H, endData] using hr.2.2.1)
  have h := hQ r
  rw [hb] at h
  have hid (x : Sph) : lift (changeSky 0 (pt x)) = (x:Fit.E3) := by
    rw [← direction_apply_map, directionMap_zero]
    rfl
  simpa [data, endData, hid] using h

end ReissnerNordstrom

end NullPenrose.Uniformization.Bondi
