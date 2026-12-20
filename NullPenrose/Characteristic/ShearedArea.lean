module

public import NullPenrose.Characteristic.ShearedCartan

/-!
# Smooth positive density through a sheared inner branch

The lower radius follows from focusing and compactness of the initial
sphere. A smooth positive continuation of the determinant across the
boundary supplies globally differentiable representatives. It agrees
locally with the actual determinant everywhere on the physical segment.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Screen

/-- Regularity of the primitive fields only. The matter density may jump
to zero at the moving cut. -/
structure Smooth (T u : V3 → ℝ) (D : ℝ → V3 → Endo) (F : Fields) : Prop where
  time : ContDiff ℝ 2 T
  delay : ContDiff ℝ 2 u
  coframe : ContDiff ℝ 2 (Function.uncurry D)
  torsion : ContDiff ℝ 1 (Function.uncurry F.W)
  trace : ContDiff ℝ 1 (fun x => F.Wout (T x) x)
  matter : ContinuousOn (fun p : ℝ × ℝ × ℝ => F.e p.1 (nVec p.2.1 p.2.2))
    {p | p.1 ∈ Icc 0 (T (nVec p.2.1 p.2.2))}
  vacuum : ∀ θ φ s, T (nVec θ φ) < s → F.e s (nVec θ φ) = 0

namespace GraphCoframe

variable (G : GraphCoframe)

def C (z : Base) : Endo := innerMap G.u G.T G.D z.1 z.2

def rawArea (z : Base) : ℝ := Screen.det z.2 (G.C z)

lemma rawArea_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    G.rawArea (s, nVec ω.1 ω.2) = (G.ray ω).X.r s ^ 2 := by
  dsimp only [rawArea, C]
  rw [det_eq (hat_frame G.b ω.1 ω.2) (G.realize ω s hs), frame_det,
    Dt_eq, (G.ray ω).X.r_sq hs.1]

lemma lower_area :
    ∃ d : ℝ, 0 < d ∧ ∀ ω, ∀ s ∈ Icc 0 (G.ray ω).X.T, d ≤ G.rawArea (s, nVec ω.1 ω.2) := by
  obtain ⟨z, hz, _⟩ := exists_skyDomain_nVec (nVec_unit 0 0)
  obtain ⟨y, _, hy⟩ := isCompact_skyDomain.exists_isMinOn ⟨z, hz⟩ G.ri_continuous.continuousOn
  refine ⟨(G.ray y).X.r 0 ^ 2, pow_pos ((G.ray y).X.r_pos le_rfl) _, ?_⟩
  intro ω s hs
  obtain ⟨p, hp, he⟩ := exists_skyDomain_nVec (nVec_unit ω.1 ω.2)
  have hmin : (G.ray y).X.r 0 ≤ (G.ray p).X.r 0 := hy hp
  have ha := G.rawArea_eq p (s := 0) ⟨le_rfl, (G.ray p).X.hT.le⟩
  rw [he, G.rawArea_eq ω ⟨le_rfl, (G.ray ω).X.hT.le⟩] at ha
  have h := (monotone_excess (G.ray ω).X) ⟨le_rfl, (G.ray ω).X.hT.le⟩ hs hs.1
  rw [G.rawArea_eq ω hs]
  refine (pow_le_pow_left₀ ((G.ray y).X.r_pos le_rfl).le hmin 2).trans ?_
  rw [← ha]
  exact pow_le_pow_left₀ ((G.ray ω).X.r_pos le_rfl).le (by linarith [hs.1]) _

def lower : ℝ := G.lower_area.choose

lemma lower_pos : 0 < G.lower := G.lower_area.choose_spec.1

/-- Positive extension for evaluating global derivatives. -/
def q (z : Base) : ℝ := G.lower * Fid (G.rawArea z / G.lower)

lemma q_pos (z : Base) : 0 < G.q z := mul_pos G.lower_pos (Fid_pos _)

lemma q_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    G.q (s, nVec ω.1 ω.2) = (G.ray ω).X.r s ^ 2 := by
  have hm : 1 ≤ G.rawArea (s, nVec ω.1 ω.2) / G.lower :=
    (one_le_div G.lower_pos).mpr (G.lower_area.choose_spec.2 ω s hs)
  rw [q, Fid_eq ((by norm_num : (1:ℝ) / 2 ≤ 1).trans hm), mul_div_cancel₀ _ G.lower_pos.ne', G.rawArea_eq ω hs]

def r (z : Base) : ℝ := Real.sqrt (G.q z)

lemma r_pos (z : Base) : 0 < G.r z := Real.sqrt_pos.mpr (G.q_pos _)

lemma r_sq (z : Base) : G.r z ^ 2 = G.q z := Real.sq_sqrt (G.q_pos _).le

lemma r_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    G.r (s, nVec ω.1 ω.2) = (G.ray ω).X.r s := by
  rw [r, G.q_eq ω hs, Real.sqrt_sq ((G.ray ω).X.r_pos hs.1).le]

def R (x : V3) : ℝ := G.r (G.T x, x)

lemma R_pos (x : V3) : 0 < G.R x := G.r_pos _

lemma R_eq (θ φ : ℝ) : G.R (nVec θ φ) = G.T (nVec θ φ) + G.u (nVec θ φ) := by
  let ω := (θ, φ)
  change G.r (G.T (nVec ω.1 ω.2), nVec ω.1 ω.2) =
    G.T (nVec ω.1 ω.2) + G.u (nVec ω.1 ω.2)
  rw [← G.graph ω, ← G.radius ω, G.r_eq ω ⟨(G.ray ω).X.hT.le, le_rfl⟩,
    (G.ray ω).X.r_tail le_rfl]

lemma C_graph (x : V3) : G.C (G.T x, x) =
    (G.T x + G.u x) • ContinuousLinearMap.id ℝ V3 := by
  simp [C, innerMap]

end GraphCoframe

namespace Smooth

variable {G : GraphCoframe} {F : Fields} (h : Smooth G.T G.u G.D F)
include h

lemma C_C2 : ContDiff ℝ 2 G.C :=
  ((contDiff_fst.add (h.delay.comp contDiff_snd)).smul contDiff_const).add
    (((h.time.comp contDiff_snd).sub contDiff_fst).smul h.coframe)

lemma rawArea_C2 : ContDiff ℝ 2 G.rawArea := det_smooth contDiff_snd h.C_C2

lemma q_C2 : ContDiff ℝ 2 G.q :=
  contDiff_const.mul (contDiff_Fid.comp (h.rawArea_C2.div_const _))

lemma q_local (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    G.q =ᶠ[𝓝 (s, nVec ω.1 ω.2)] G.rawArea := by
  have hm : 1 ≤ G.rawArea (s, nVec ω.1 ω.2) / G.lower :=
    (one_le_div G.lower_pos).mpr (G.lower_area.choose_spec.2 ω s hs)
  have hc := h.rawArea_C2.continuous.div_const G.lower
  filter_upwards [(hc.tendsto _).eventually (eventually_gt_nhds (by linarith :
    (1:ℝ) / 2 < G.rawArea (s, nVec ω.1 ω.2) / G.lower))] with y hy
  rw [GraphCoframe.q, Fid_eq hy.le, mul_div_cancel₀ _ G.lower_pos.ne']

lemma r_C2 : ContDiff ℝ 2 G.r := h.q_C2.sqrt (fun z => (G.q_pos z).ne')

lemma R_C2 : ContDiff ℝ 2 G.R := h.r_C2.comp (h.time.prodMk contDiff_id)

end Smooth

end

end NullPenrose.Characteristic.Momentum
