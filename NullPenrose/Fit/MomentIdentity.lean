module

public import NullPenrose.Fit.Kernels
public import NullPenrose.RoundRay
public import NullPenrose.SkyTransport

/-!
# The trace moment of a round generator in the areal variable

Along the comparison ray `R(s)` of squared impact `y` the round generator `E = (s + u) Id` has the
moment `𝒯 = ∫_0^∞ 𝒦 E ds` with diagonal entries `∫ k(R)(s + u) ds` and `∫ K(R)(s + u) ds`
(`RoundRay.IsRound.Tm00`, `Tm11`). The fitting homotopy (`Fit.Homotopy`) uses the same moment
written in the areal variable, `𝒯⁺(u, a, d) = ½∫_a^∞ (k + K)(s(R) + u) dR/D`
(`DelayAndDegree.T0plus`). The substitution `s = s(R)`, `ds = dR/D`, identifies them:

* `integral_roundMoment`: `∫_0^∞ (k + K)(R(s))(s + u) ds = 2𝒯⁺(u, a, √y)`;
* `plus_Tm_roundRay`: the complex-linear part of the moment of the solved round ray is
  `𝒯⁺ = 𝒯⁺(u, a, √y)`.
-/

@[expose] public section

namespace NullPenrose.Fit

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree NullPenrose.RayFamily
open NullPenrose.Matrix2x2

variable {a y : ℝ}

lemma D_sqrt_eq (hy0 : 0 ≤ y) (R : ℝ) : D a (Real.sqrt y) R = DY a y R := by
  rw [D_eq, Real.sq_sqrt hy0]

lemma travel_sqrt_eq (hy0 : 0 ≤ y) (R : ℝ) : travel a (Real.sqrt y) R = travelY a y R := by
  rw [travel_eq, Real.sq_sqrt hy0]

/-- `Kray = K` along the ray. -/
lemma Kray_eq_Kker (d : ℝ) (R : ℝ → ℝ) (s : ℝ) :
    Green.Kray a d R (NonzeroImpactAndBalance.lr a d R) s = Kker a d (R s) := by
  unfold Green.Kray Green.kp NonzeroImpactAndBalance.lr Kker
  ring

/-- **Substitution `s = s(R)` in the trace moment.** -/
theorem integral_roundMoment (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) {u : ℝ}
    (hg : IntegrableOn (fun s => (k a (rayY a y s) + Kker a (Real.sqrt y) (rayY a y s)) *
      (s + u)) (Ioi 0)) :
    ∫ s in Ioi (0:ℝ), (k a (rayY a y s) + Kker a (Real.sqrt y) (rayY a y s)) * (s + u) =
      2 * T0plus u a (Real.sqrt y) := by
  have hY : y ∈ YD a := SkyTransport.YD_of_sub ha hy0 hy
  have hS : Subcrit a (Real.sqrt y) := ⟨ha, Real.sqrt_nonneg _, RoundRay.sqrt_lt_dc ha hy⟩
  set g : ℝ → ℝ := fun s => (k a (rayY a y s) + Kker a (Real.sqrt y) (rayY a y s)) * (s + u)
  have hpos : ∀ x ∈ Ioi a, 0 < travelY a y x := fun x hx => by
    have h := strictMonoOn_travelY ha hY (show a ∈ Ici (a / 2) by simp; linarith)
      (show x ∈ Ici (a / 2) by simp; linarith [hx.out]) hx
    rwa [travelY_self] at h
  have hnn : ∀ x ∈ Ici a, 0 ≤ travelY a y x := fun x hx => by
    rcases (show a ≤ x from hx).lt_or_eq with h | h
    · exact (hpos x h).le
    · rw [← h, travelY_self]
  -- continuity of `g` on `(0, ∞)`
  have hgc : ContinuousOn g (Ioi 0) := fun s hs => by
    have hs0 : (0:ℝ) < s := hs
    have hRs : ContinuousAt (rayY a y) s :=
      continuousAt_rayY_s ha hY (lt_trans (travelY_half_neg ha hY) hs0)
    have hRa : a ≤ rayY a y s := a_le_rayY ha hY hs0.le
    have hR0 : 0 < rayY a y s := lt_of_lt_of_le ha hRa
    have hk : ContinuousAt (k a) (rayY a y s) := by
      unfold k; exact continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero _ hR0.ne')
    have hl : ContinuousAt (lker a (Real.sqrt y)) (rayY a y s) :=
      (hS.hasDerivAt_primitive hS.continuousOn_lDens' hRa).continuousAt
    have hD : ContinuousAt (D a (Real.sqrt y)) (rayY a y s) := continuousAt_D a _ hR0.ne'
    have hK : ContinuousAt (Kker a (Real.sqrt y)) (rayY a y s) := by
      unfold Kker
      exact hk.add (((continuousAt_const.mul hD).mul hl).div (continuousAt_id.pow 4)
        (pow_ne_zero _ hR0.ne'))
    exact (((hk.comp hRs).add (hK.comp hRs)).mul (continuousAt_id.add continuousAt_const))
      |>.continuousWithinAt
  -- the composite on `(a, ∞)`
  have hcomp : ∀ x ∈ Ioi a, (g ∘ travelY a y) x * (1 / DY a y x) =
      (k a x * (travel a (Real.sqrt y) x + u) +
        Kker a (Real.sqrt y) x * (travel a (Real.sqrt y) x + u)) / D a (Real.sqrt y) x := by
    intro x hx
    have hx2 : a / 2 < x := by linarith [hx.out]
    simp only [g, Function.comp_apply, rayY_travelY ha hY hx2, travel_sqrt_eq hy0, D_sqrt_eq hy0]
    ring
  have hint2 : IntegrableOn (fun x => (k a x * (travel a (Real.sqrt y) x + u) +
      Kker a (Real.sqrt y) x * (travel a (Real.sqrt y) x + u)) / D a (Real.sqrt y) x) (Ioi a) := by
    have h : IntegrableOn (fun x => Lker a (Real.sqrt y) * (critDens a (Real.sqrt y) x *
        travel a (Real.sqrt y) x + u * critDens a (Real.sqrt y) x)) (Ioi a) :=
      ((integrableOn_critDens_travel hS).add ((integrableOn_critDens hS).const_mul u)).const_mul
        (Lker a (Real.sqrt y))
    refine IntegrableOn.congr_fun h (fun x (hx : x ∈ Ioi a) => ?_) measurableSet_Ioi
    have hxa : a ≤ x := le_of_lt hx
    have hD := hS.Dpos hxa
    have hL := hS.Lker_pos
    simp only [critDens]
    field_simp
  have key := integral_comp_mul_deriv_Ioi (f := travelY a y) (f' := fun x => 1 / DY a y x)
    (g := g) (a := a)
    ((continuousOn_travelY ha hY).mono fun x (hx : a ≤ x) => show a / 2 ≤ x by linarith)
    (tendsto_travelY ha hY)
    (fun x hx => (hasDerivAt_travelY_R ha hY (by linarith [hx.out])).hasDerivWithinAt)
    (hgc.mono fun s ⟨x, hx, hxs⟩ => hxs ▸ hpos x hx)
    ((integrableOn_Ici_iff_integrableOn_Ioi (f := g) (b := 0)).2 hg |>.mono_set fun s ⟨x, hx, hxs⟩ =>
      hxs ▸ (hnn x hx : 0 ≤ travelY a y x))
    ((integrableOn_Ici_iff_integrableOn_Ioi (b := a)).2 (IntegrableOn.congr_fun hint2
      (fun x (hx : x ∈ Ioi a) => (hcomp x hx).symm) measurableSet_Ioi))
  rw [travelY_self] at key
  rw [← key, setIntegral_congr_fun measurableSet_Ioi hcomp]
  unfold T0plus Tcof
  ring

/-- **The moment of a solved round ray**: `𝒯⁺ = 𝒯⁺(u, a, √y)`. -/
theorem plus_Tm_roundRay (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2) {u : ℝ} (hu : 0 < u)
    (H : M2) :
    plus (RoundRay.roundRay a y u ha hy0 hy hu H).Tm = ((T0plus u a (Real.sqrt y) : ℝ) : ℂ) := by
  set N := RoundRay.roundRay a y u ha hy0 hy hu H
  have hN : RoundRay.IsRound N := RoundRay.isRound_roundRay ha hy0 hy hu H
  have h0 := hN.Tm00
  have h1 := hN.Tm11
  have h01 := hN.Tm01
  have h10 := hN.Tm10
  have ik := hN.integrableOn_kσ
  have iK := hN.integrableOn_Kσ
  have eK : ∀ s, Green.Kray N.a N.d N.R (NonzeroImpactAndBalance.lr N.a N.d N.R) s =
      Kker a (Real.sqrt y) (rayY a y s) := fun s => Kray_eq_Kker _ _ s
  simp only [eK] at h1 iK
  have hsum : N.Tm 0 0 + N.Tm 1 1 = 2 * T0plus u a (Real.sqrt y) := by
    rw [h0, h1, ← integral_add ik iK]
    have e : ∀ s, k N.a (N.R s) * (s + N.X.u) + Kker a (Real.sqrt y) (rayY a y s) * (s + N.X.u) =
        (k a (rayY a y s) + Kker a (Real.sqrt y) (rayY a y s)) * (s + u) := fun s => by
      show k a (rayY a y s) * (s + u) + Kker a (Real.sqrt y) (rayY a y s) * (s + u) = _
      ring
    simp only [e]
    exact integral_roundMoment ha hy0 hy ((ik.add iK).congr_fun (fun s _ => e s) measurableSet_Ioi)
  apply Complex.ext
  · simp only [plus]
    rw [hsum]; simp
  · simp only [plus, h01, h10]; simp

end

end NullPenrose.Fit
