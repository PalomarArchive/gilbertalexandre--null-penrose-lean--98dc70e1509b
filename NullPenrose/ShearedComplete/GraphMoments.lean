module

public import NullPenrose.ShearedComplete.CoframeProfiles

/-!
# Identification of the fitted moments with the Green matrix

The rank-one expression is the anisotropic term in the second row of the
comparison kernel. The round part has a closed integral, and the remaining
two scalar densities are supported on the physical segment.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2

def firstWeight (N : NonzeroImpactRay) (s : ℝ) := k N.a (N.R s)

def secondWeight (N : NonzeroImpactRay) (s : ℝ) :=
  Green.Kray N.a N.d N.R (lr N.a N.d N.R) s

def traceChange (N : NonzeroImpactRay) (s : ℝ) :=
  firstWeight N s * frame N s 0 0 + secondWeight N s * frame N s 1 1 -
    (firstWeight N s + secondWeight N s) * (s + N.X.u)

def twistChange (N : NonzeroImpactRay) (s : ℝ) :=
  secondWeight N s * frame N s 1 0 - firstWeight N s * frame N s 0 1

lemma weight_eq {N : NonzeroImpactRay} {a s θ φ : ℝ} {b : V3 → V3}
    (h : Aligned N a b θ φ) (hs : 0 ≤ s) :
    firstWeight N s = kY a (sqS b θ φ) s ∧
    secondWeight N s = kY a (sqS b θ φ) s + sqS b θ φ * hY a (sqS b θ φ) s := by
  rw [firstWeight, secondWeight, Kray_eq_Kker, h.ray hs, h.ha, h.hd]
  exact ⟨rfl, Kker_eq_kY_hY (dot_self_nonneg' _)⟩

lemma baseline {N : NonzeroImpactRay} {a θ φ : ℝ} {b : V3 → V3}
    (h : Aligned N a b θ φ) (hu : 0 < N.X.u) :
    IntegrableOn (fun s => (firstWeight N s + secondWeight N s) * (s + N.X.u)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), (firstWeight N s + secondWeight N s) * (s + N.X.u)) =
      2 + 2 * N.L * (N.X.u - intercept N.a N.d) := by
  have ha : 0 < a := h.ha ▸ N.hr.ha
  have hy : 0 ≤ sqS b θ φ := dot_self_nonneg' _
  have hpt : EqOn (fun s => (firstWeight N s + secondWeight N s) * (s + N.X.u))
      (fun s => kK a (sqS b θ φ) s * (s + N.X.u)) (Ioi 0) := by
    intro s hs
    simp only [firstWeight, secondWeight, Kray_eq_Kker, h.ray (le_of_lt hs), h.ha, h.hd, kK]
  exact ⟨(integrableOn_kK_σ ha hy h.hy.2 _ hu).congr_fun hpt.symm measurableSet_Ioi,
    by rw [setIntegral_congr_fun measurableSet_Ioi hpt, sigma_round ha hy h.hy.2 _ hu,
      NonzeroImpactRay.L, h.ha, h.hd]⟩

lemma truncate {f : ℝ → ℝ} {T : ℝ} (ht : 0 < T) (hi : IntegrableOn f (Ioi 0))
    (hz : ∀ s, T < s → f s = 0) :
    ∫ s in Ioi (0 : ℝ), f s = ∫ s in (0:ℝ)..T, f s := by
  rw [← Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hi.mono_set (fun _ hs => hs.1)) (hi.mono_set (Ioi_subset_Ioi ht.le)),
    intervalIntegral.integral_of_le ht.le]
  have he : EqOn f (fun _ => 0) (Ioi T) := fun s hs => hz _ hs
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  simp

lemma trace_moment {N : NonzeroImpactRay} {a θ φ : ℝ} {b : V3 → V3}
    (h : Aligned N a b θ φ) (hu : 0 < N.X.u) :
    (plus N.Tm).re = 1 + N.L * (N.X.u - intercept N.a N.d) +
      (∫ s in (0:ℝ)..N.X.T, traceChange N s) / 2 := by
  obtain ⟨hi,he⟩ := baseline h hu
  have hd : IntegrableOn (traceChange N) (Ioi 0) :=
    ((N.integrableOn_kx 0).add (N.integrableOn_Ky 1)).sub hi
  have hz : ∀ s, N.X.T < s → traceChange N s = 0 := by
    intro s hs
    simp [traceChange, frame_tail N hs.le]
    ring
  have ht : (∫ s in Ioi (0:ℝ), traceChange N s) = N.Tm 0 0 + N.Tm 1 1 -
      (2 + 2 * N.L * (N.X.u - intercept N.a N.d)) := by
    rw [← he, N.Tm_row0, N.Tm_row1, ← integral_add (N.integrableOn_kx 0) (N.integrableOn_Ky 1)]
    exact integral_sub ((N.integrableOn_kx 0).add (N.integrableOn_Ky 1)) hi
  rw [← truncate N.X.hT hd hz, ht]
  simp only [plus]
  ring

lemma twist_moment (N : NonzeroImpactRay) :
    (plus N.Tm).im = (∫ s in (0:ℝ)..N.X.T, twistChange N s) / 2 := by
  have hd : IntegrableOn (twistChange N) (Ioi 0) :=
    (N.integrableOn_Ky 0).sub (N.integrableOn_kx 1)
  have hz : ∀ s, N.X.T < s → twistChange N s = 0 := by
    intro s hs
    simp [twistChange, frame_tail N hs.le]
  rw [← truncate N.X.hT hd hz, plus, N.Tm_row1 0, N.Tm_row0 1]
  change (_ - _) / 2 = _
  rw [← integral_sub (N.integrableOn_Ky 0) (N.integrableOn_kx 1)]
  rfl



namespace Shape

variable {S : Shape} {G : GraphCoframe} (ht : S.T = G.T) (hd : S.D = G.D)
include ht hd

def point (G : GraphCoframe) (ω : ℝ × ℝ) : Arg :=
  (nVec ω.1 ω.2, G.b (nVec ω.1 ω.2))

lemma changes_eq (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (G.ray ω).X.T) :
    traceChange (G.ray ω) s = S.re.density G.a (sqS G.b ω.1 ω.2) (point G ω) s ∧
    twistChange (G.ray ω) s = S.im.density G.a (sqS G.b ω.1 ω.2) (point G ω) s := by
  let d := Real.sqrt (sqS G.b ω.1 ω.2)
  have hsq : d ^ 2 = sqS G.b ω.1 ω.2 := Real.sq_sqrt (dot_self_nonneg' _)
  have hb : d • ehat G.b ω.1 ω.2 0 = G.b (nVec ω.1 ω.2) :=
    (b_eq_adapted G.htan _ _).symm
  have hr := S.re_aligned (hat_frame G.b ω.1 ω.2) G.a d s
  have hi := S.im_aligned (hat_frame G.b ω.1 ω.2) G.a d s
  rw [hb, hsq, ht, hd] at hr hi
  obtain ⟨h1,h2⟩ := weight_eq (G.aligned ω) hs.1
  rw [point, hr, hi, traceChange, twistChange, h1, h2, G.expansion ω _ hs, G.graph]
  simp [adj, block]
  constructor <;> ring

lemma integrals_eq (ω : ℝ × ℝ) :
    (∫ s in (0:ℝ)..(G.ray ω).X.T, traceChange (G.ray ω) s) =
      S.re.numerator G.a (sqS G.b ω.1 ω.2) (point G ω) ∧
    (∫ s in (0:ℝ)..(G.ray ω).X.T, twistChange (G.ray ω) s) =
      S.im.numerator G.a (sqS G.b ω.1 ω.2) (point G ω) := by
  have hT : S.τ (point G ω).1 = (G.ray ω).X.T := by
    rw [point, S.τ_eq (nVec_dot_self _ _), ht, G.graph]
  have h1 : S.re.T (point G ω).1 = (G.ray ω).X.T := hT
  have h2 : S.im.T (point G ω).1 = (G.ray ω).X.T := hT
  simp only [Profile.numerator, h1, h2]
  constructor
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (G.ray ω).X.hT.le]
    exact fun _ hs => (changes_eq ht hd ω hs).1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le (G.ray ω).X.hT.le]
    exact fun _ hs => (changes_eq ht hd ω hs).2

omit ht hd in
lemma profile_delay (P : Profile) (G : GraphCoframe) (ω : ℝ × ℝ) :
    P.numerator G.a (sqS G.b ω.1 ω.2) (point G ω) / 2 =
      (G.ray ω).L * P.correction G.a (point G ω) := by
  have h : (G.ray ω).L = LY G.a (sqS G.b ω.1 ω.2) := by
    rw [NonzeroImpactRay.L, (G.aligned ω).ha, (G.aligned ω).hd, LY_eq (show 0 ≤ sqS G.b ω.1 ω.2 from dot_self_nonneg' _)]
  have h0 := (G.ray ω).L_pos
  rw [Profile.correction, show impact (point G ω) = sqS G.b ω.1 ω.2 from rfl, ← h]
  field_simp

theorem moment (ω : ℝ × ℝ) :
    ((G.ray ω).ζr).re = Lker G.a (Real.sqrt (sqS G.b ω.1 ω.2)) *
      (divS G.b ω.1 ω.2 / 2 + G.u (nVec ω.1 ω.2) -
       intercept G.a (Real.sqrt (sqS G.b ω.1 ω.2)) + S.re.correction G.a (point G ω)) ∧
    ((G.ray ω).ζr).im = Lker G.a (Real.sqrt (sqS G.b ω.1 ω.2)) *
      (curlS G.b ω.1 ω.2 / 2 + S.im.correction G.a (point G ω)) := by
  have hu : 0 < (G.ray ω).X.u := by rw [G.radius]; exact G.upos _ _
  have hr := trace_moment (G.aligned ω) hu
  have hi := twist_moment (G.ray ω)
  obtain ⟨er, ei⟩ := integrals_eq ht hd ω
  rw [er, profile_delay] at hr
  rw [ei, profile_delay] at hi
  have hz : (G.ray ω).ζr = ((G.ray ω).L : ℂ) * plus (G.ray ω).H +
      plus (G.ray ω).Tm - 1 := by
    rw [NonzeroImpactRay.ζr, NonzeroImpactRay.M, plus_sub, plus_add, plus_smul, plus_one]
  rw [hz, (G.aligned ω).hH, plus_Hadapt, plus_Hframe]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.one_im, hr, hi, NonzeroImpactRay.L,
    (G.aligned ω).ha, (G.aligned ω).hd, G.radius]
  constructor <;> ring

theorem fit_plus (P : S.Matched G.u) (ha : G.a = P.a) (hb : G.b = P.b) (ω : ℝ × ℝ) :
    (G.ray ω).ζr = P.ζ := by
  obtain ⟨hr,hi⟩ := moment ht hd ω
  rw [ha,point,hb] at hr hi
  exact Complex.ext (hr.trans (P.divergence _ _)) (hi.trans (P.curl _ _))

end Shape

end

end NullPenrose.ShearedFit
