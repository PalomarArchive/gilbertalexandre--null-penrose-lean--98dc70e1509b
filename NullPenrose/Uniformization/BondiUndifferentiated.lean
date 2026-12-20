module

public import NullPenrose.Uniformization.BondiMaxwellDensity

/-!
# The Maxwell test without differentiated end bounds

On the graph domain the two intrinsic Maxwell equations supply the
transport identity. Smoothness on each strip suffices. The global
flux bound follows from the decay of total incoming and outgoing energy.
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

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder NullPenrose.NonzeroImpactAndBalance
open Collar (atH)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Light

variable (O : Observer) (D : Gauge) (W U : EM.TwoForm)
  {S : Expansion} {T : Radiation} {C : Cut}

lemma affine_wave_smooth (hc : ContDiff ℝ 4 D.chart) :
    ContDiff ℝ 2 (radiation O D W U).star := by
  have hE : ContDiff ℝ 2 (D.extension ∘ backwards O) :=
    ((D.extension_smooth hc).of_le (by norm_num)).comp (backwards_smooth O)
  have hQ := ((D.order.integrate (by decide : 0 < 2)).smooth.comp hE).exp
  have hU : ContDiff ℝ 2 (fun z => O.U (backwards O z).2) := O.U_C2.comp (backwards_smooth O).snd
  exact hQ.smul (hU.clm_apply (U.radiation_C2.comp ((change_smooth O).comp hE)))

variable {O D W U}

/-- The intrinsic duality and residual energy conditions, confined to
the exterior of the initial cut. -/
structure SourceAbove (C : Cut) (S : Expansion) (T : Radiation) (W U : EM.TwoForm) : Prop where
  field : ∀ r (x : Sph), C.radius (pt x) ≤ r → W.ClosedAt (atH (r,pt x))
  companion : ∀ r (x : Sph), C.radius (pt x) ≤ r → U.ClosedAt (atH (r,pt x))
  paired : ∀ r (x : Sph), C.radius (pt x) ≤ r →
    let z := (r,pt x)
    Dual (reciprocal (S.A z)) (pt x) (U.radiation z) (W.radiation z)
  remaining : ∀ r (x : Sph), C.radius (pt x) ≤ r →
    let z := (r,pt x)
    let B := reciprocal (S.A z)
    let p := density U z
    let b := density W z
    Matter.Cone B r (T.j z - focus B r (U.radiation z))
      (T.e z - (p^2 + b^2)) (T.J z - momentum p b (U.radiation z) (W.radiation z))

variable (H : Rays O D S T) (hd : ∀ x : Sph, C.radius (pt x) ≤ D.tilted O 0 (pt x))

lemma covers_graph (hd : ∀ x : Sph, C.radius (pt x) ≤ D.tilted O 0 (pt x))
    {s : ℝ} (hs : 0 ≤ s) (x : Sph) : C.radius (pt x) ≤ D.tilted O s (pt x) :=
  (hd x).trans (div_le_div_of_nonneg_right ((D.rays (pt x)).radius.monotone hs) (O.fpos _).le)

include hd

theorem SourceAbove.cone (h : SourceAbove C S T W U)
    (ω : RN.Angle) {s : ℝ} (hs : 0 ≤ s) :
    (radiation O D W U).Cone H.smoothData.toComplete ω s := by
  have hr := covers_graph hd hs (sourceAt O ω)
  let x := sourceAt O ω
  let z := position O D ω s
  let B := D.cometric O S s (pt x)
  let b := logSlope O D.R s (pt x)
  let L := D.scale O s (pt x)
  let v := U.radiation z
  let w := W.radiation z
  have hp : Matter.Positive B (pt x) := (H.normalized hs x).positive
  have hx := pt_dot_self x
  have hv : v ⬝ᵥ pt x = 0 := tproj_tangent hx _
  have hw : w ⬝ᵥ pt x = 0 := tproj_tangent hx _
  have ht : b ⬝ᵥ pt x = 0 := by
    unfold b
    rw [logSlope,add_dotProduct,neg_dotProduct,smul_dotProduct,
      O.btan hx,tgrad_tan _ _ hx,smul_zero,neg_zero,zero_add]
  have hh : Dual B (pt x) v w := h.paired z.1 x hr
  have hj : T.J z ⬝ᵥ pt x = 0 := (H.matter _ hs x).2
  have hφ : 0 < L := D.scale_pos O _ _
  have hd : 0 < z.1 := radius_pos O D ω hs
  have h₁ : flux O D U (s,RN.sky ω) = electric B b w z.1 (density U z) := by
    rw [flux_split O D U ω hs]
    change density U z + b ⬝ᵥ crossProduct v (pt x) / z.1 = _
    rw [hh.current_electric,dotProduct_comm b,hp.symm]
    rfl
  have h₂ : flux O D W (s,RN.sky ω) = magnetic B b v z.1 (density W z) := by
    rw [flux_split O D W ω hs]
    change density W z + b ⬝ᵥ crossProduct w (pt x) / z.1 = _
    rw [hh.current_magnetic,dotProduct_neg,neg_div,dotProduct_comm b,hp.symm,← sub_eq_add_neg]
    rfl
  have he := hh.transform hp hx ht hv hw hd hj hφ (h.remaining z.1 x hr)
  change Maxwell.Dominant ((H.ray ω).M s)
    (Momentum.project (axes ω) ((radiation O D W U).star (s,RN.sky ω)))
    (H.smoothData.mixed ω s) _ _ (flux O D U (s,RN.sky ω)) (flux O D W (s,RN.sky ω))
  rw [H.projected_mixed,projection O D W U ω hs,h₁,h₂]
  refine dominant ω H hs (v := L⁻¹ • v) (w := L⁻¹ • w) (J := D.mixedFlux O T s (pt x))
    (by rw [smul_dotProduct,hv,smul_zero]) (by rw [smul_dotProduct,hw,smul_zero]) ?_ he
  change crossProduct (L⁻¹ • v) (pt x) = B (L⁻¹ • w)
  simp [hh.current_electric]

theorem SourceAbove.closed (h : SourceAbove C S T W U) :
    (radiation O D W U).Closed H.smoothData.toComplete := by
  have hd' : ∀ s, 0 < s → ∀ x : Sph, U.ClosedAt (atH (D.tilted O s (pt x),pt x)) :=
    fun _ hs x => h.companion _ x (covers_graph hd hs.le x)
  let F := U.pull (chart O D H.chart)
  constructor
  · have h : Continuous (fun ω => F.density (0,RN.sky ω)) :=
      F.density_C2.continuous.comp (continuous_const.prodMk continuous_nVec)
    exact h.congr fun ω => (rho W U H ω 0 le_rfl).symm
  · intro ω
    have h : Continuous (fun s => F.density (s,RN.sky ω)) :=
      F.density_C2.continuous.comp (continuous_id.prodMk continuous_const)
    exact h.continuousOn.congr (rho W U H ω)
  intro ω t ht'
  have h₀ : U.ClosedAt ((chart O D H.chart).f (atH (t,RN.sky ω))) := by
    rw [on_sheet O D H.chart ht'.le]
    exact hd' t ht' (sourceAt O ω)
  have hv : F.ClosedAt (atH (t,RN.sky ω)) :=
    h₀.pullback (at_sky O D H.chart (nVec_dot_self _ _))
  have he : jdiv F.current t ω.1 ω.2 =
      divZS (radiation O D W U).displacement t ω := by
    have h₁ := F.current_C2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have h₂ : ContDiff ℝ 1 (radiation O D W U).displacement.uncurry :=
      (Horizon.cross_smooth (affine_wave_smooth O D W U H.chart) contDiff_snd).of_le (by norm_num)
    rw [jdiv_slice h₁]
    exact divS_congr_S2 (contDiff_slice h₁ t) (contDiff_slice h₂ t)
      (fun θ φ => congrArg (fun v => crossProduct v (nVec θ φ))
        (pulled_wave O D H.chart U (θ,φ) ht')) ω.1 ω.2
  rw [← he]
  refine (F.conservation t ω.1 ω.2 hv).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht'] with u hu
  exact rho W U H ω u (le_of_lt hu)

theorem SourceAbove.fluxData (h : SourceAbove C S T W U) (hz : RegularFields S T)
    (hj : Uniform 4 T.j) (he : Uniform 4 T.e) :
    (radiation O D W U).FluxData H.smoothData :=
  ⟨affine_wave_smooth O D W U H.chart,h.closed H hd,
    fun ω _ hs _ => h.cone H hd ω hs.le,
    bounded_density H hz hj he _ fun ω _ hs => h.cone H hd ω hs⟩

omit hd

theorem SourceAbove.rotate {c d : ℝ} (h : SourceAbove C S T W U) (hc : c^2+d^2 = 1) :
    SourceAbove C S T (combine c (-d) W U) (combine c d U W) where
  field r x hr := closed_combine _ _ _ _ (h.field r x hr) (h.companion r x hr)
  companion r x hr := closed_combine _ _ _ _ (h.companion r x hr) (h.field r x hr)
  paired r x hr := by
    dsimp only
    rw [radiation_combine,radiation_combine]
    exact (h.paired r x hr).rotate c d
  remaining r x hr := by
    dsimp only
    rw [radiation_combine,radiation_combine,density_combine,density_combine,
      momentum_rotate hc,energy_rotate hc,(h.paired r x hr).focus_rotate hc]
    exact h.remaining r x hr

end Light

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
