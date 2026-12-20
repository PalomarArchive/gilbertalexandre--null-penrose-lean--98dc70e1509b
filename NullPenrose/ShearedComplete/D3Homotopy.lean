module

public import NullPenrose.ShearedComplete.D3BanachFit
public import NullPenrose.ShearedComplete.D3Matching

/-!
# The untruncated homotopy for a complete sheared end

The continuously differentiable operators are considered on the open
domain of strictly subcritical continuous sky fields.  The normalized
complex moment is represented by its real and imaginary components.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set
open scoped ContDiff

open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open NullPenrose.SphereGreenOperator NullPenrose.Matrix2x2
open Function

noncomputable section

set_option maxHeartbeats 600000

/-- Realization of a given kernel throughout the open domain. -/
structure Field (θ : Voltage) (Q : ℝ → Arg → ℝ) where
  op : State → SF
  smooth : ContDiffOn ℝ 1 op (admissible θ)
  eq : ∀ z ∈ admissible θ, ∀ x, op z x = Q z.1 (Window.arg z x)

variable {θ : Voltage} {Q : ℝ → Arg → ℝ}

def Regular.field (h : Regular θ Q) : Field θ Q :=
  ⟨h.choose,h.choose_spec.1,fun z hz => (h.choose_spec.2 z hz).1⟩

theorem inverse (θ : Voltage) : Regular θ (fun a p => 1/Lker θ a (impact p)) := by
  refine regular fun a p h => ?_
  have hL : ContDiffAt ℝ 2 (fun q : ℝ × Arg => Lker θ q.1 (impact q.2)) (a,p) :=
    h.smooth_L.comp (g := fun v : ℝ × ℝ => Lker θ v.1 v.2)
      (f := fun v : ℝ × Arg => (v.1,impact v.2)) (a,p) (contDiffAt_fst.prodMk
      (smooth_impact.contDiffAt.comp (a,p) contDiffAt_snd))
  exact contDiffAt_const.div hL h.L_pos.ne'

def intercept (z : State) : SF := (delay uncharged).field.op z
def invLength (z : State) : SF := (inverse uncharged).field.op z
def scaleLength (z : State) : SF := (length uncharged).field.op z

def term (A : Layers) (P : Probe) (z : State) : SF := (normalized P A).field.op z

variable {z : State}

theorem avg_pos (hz : z ∈ admissible uncharged) : 0 < avg (invLength z) := by
  apply NullPenrose.Theorem12Fit.avg_pos
  intro x
  rw [invLength,(inverse uncharged).field.eq z hz]
  exact one_div_pos.mpr (hz x).L_pos

/-- Inputs actually used by the continuation argument. The residual may
carry any finite family of moving one-sided corrections. A focusing
equation and admissibility of the intervening coframes are unnecessary. -/
structure SkyInput where
  u : V3 → ℝ
  delay : ContDiff ℝ 2 u
  upos : ∀ x : V3, x ∈ S2 → 0 < u x
  atlas : Layers

def ofLayered (S : Layered) : SkyInput :=
  ⟨S.u,S.delay,S.upos,S.atlas⟩

instance : Coe Layered SkyInput := ⟨ofLayered⟩

variable (S : SkyInput)

def initial : SF := ⟨fun x => S.u (pt x),S.delay.continuous.comp continuous_pt⟩

def interpolant (t : ℝ) : SF :=
  ContinuousMap.const Sph (mean S.u) + t • (initial S - ContinuousMap.const Sph (mean S.u))

def realPart (t : ℝ) (z : State) :=
  interpolant S t - intercept z + t • term S.atlas Probe.trace z

def imagPart (t : ℝ) (z : State) := t • term S.atlas Probe.twist z

def offset (z : State) (q : SF) := avg q / avg (invLength z)

def balance (z : State) (q : SF) := offset z q • invLength z - q

def source (t : ℝ) (z : State) : SF × SF :=
  ((2:ℝ) • balance z (realPart S t z),(2:ℝ) • balance z (imagPart S t z))

def hom (t : ℝ) (z : State) : State :=
  (z.1 - avg (intercept z) + mean S.u,hodgeOp (source S t z))

theorem balance_mean (hz : z ∈ admissible uncharged) (q : SF) :
    avg (balance z q) = 0 := by
  rw [balance,offset,avg_sub,avg_smul,div_mul_cancel₀ _ (avg_pos hz).ne',sub_self]

theorem source_mean (t : ℝ) (hz : z ∈ admissible uncharged) :
    avg (source S t z).1 = 0 ∧ avg (source S t z).2 = 0 := by
  simp [source,avg_smul,balance_mean hz]

/-- Smoothness of the unscaled forcing in the two source components. -/
theorem forcing_contDiff (t : ℝ) (hz : z ∈ admissible uncharged) :
    ContDiffAt ℝ 1 (realPart S).uncurry (t,z) ∧
      ContDiffAt ℝ 1 (imagPart S).uncurry (t,z) := by
  have hV := (admissible_open uncharged).mem_nhds hz
  have hi : ContDiff ℝ 1 (interpolant S) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hc : ContDiffAt ℝ 1 intercept z := (delay uncharged).field.smooth.contDiffAt hV
  have hT (P : Probe) : ContDiffAt ℝ 1 (term S.atlas P) z :=
    (normalized P S.atlas).field.smooth.contDiffAt hV
  exact ⟨((hi.contDiffAt.comp (t,z) contDiffAt_fst).sub (hc.comp (t,z) contDiffAt_snd)).add
    (contDiffAt_fst.smul ((hT Probe.trace).comp (t,z) contDiffAt_snd)),
    contDiffAt_fst.smul ((hT Probe.twist).comp (t,z) contDiffAt_snd)⟩

theorem source_contDiff (t : ℝ) (hz : z ∈ admissible uncharged) :
    ContDiffAt ℝ 1 (source S).uncurry (t,z) := by
  have hv : ContDiffAt ℝ 1 invLength z :=
    (inverse uncharged).field.smooth.contDiffAt ((admissible_open _).mem_nhds hz)
  have hI : ContDiffAt ℝ 1 (fun q : ℝ × State => invLength q.2) (t,z) :=
    hv.comp (t,z) contDiffAt_snd
  have hb {F : ℝ × State → SF} (h : ContDiffAt ℝ 1 F (t,z)) :
      ContDiffAt ℝ 1 (fun q : ℝ × State => (2:ℝ) • balance q.2 (F q)) (t,z) := by
    have hA : ContDiffAt ℝ 1 (fun q => avg (F q)) (t,z) :=
      avgL.contDiff.contDiffAt.comp (t,z) h
    have hB : ContDiffAt ℝ 1 (fun q : ℝ × State => avg (invLength q.2)) (t,z) :=
      avgL.contDiff.contDiffAt.comp (t,z) hI
    exact (show ContDiffAt ℝ 1 (fun _ : ℝ × State => (2:ℝ)) (t,z) from contDiffAt_const).smul
      (((hA.div hB (avg_pos hz).ne').smul hI).sub h)
  obtain ⟨h₁,h₂⟩ := forcing_contDiff S t hz
  exact (hb h₁).prodMk (hb h₂)

/-- Joint Fréchet differentiability in the homotopy time, the scale, and
the continuous impact field equipped with its supremum norm. -/
theorem hom_contDiff :
    ContDiffOn ℝ 1 (hom S).uncurry (univ ×ˢ admissible uncharged) := by
  rintro ⟨t,z⟩ ⟨_,hz⟩
  have hc : ContDiffAt ℝ 1 intercept z :=
    (delay uncharged).field.smooth.contDiffAt ((admissible_open _).mem_nhds hz)
  have hm : ContDiffAt ℝ 1 (fun q : ℝ × State => avg (intercept q.2)) (t,z) :=
    avgL.contDiff.contDiffAt.comp (t,z) (hc.comp (t,z) contDiffAt_snd)
  have hb := hodgeOp.contDiff.contDiffAt.comp (t,z) (source_contDiff S t hz)
  exact (((contDiffAt_snd.fst.sub hm).add contDiffAt_const).prodMk hb).contDiffWithinAt

def matrixMoment (t : ℝ) (z : State) : SF × SF :=
  (1 + scaleLength z * realPart S t z,scaleLength z * imagPart S t z)

theorem matrixMoment_contDiff :
    ContDiffOn ℝ 1 (matrixMoment S).uncurry (univ ×ˢ admissible uncharged) := by
  rintro ⟨t,z⟩ ⟨_,hz⟩
  have hc : ContDiffAt ℝ 1 scaleLength z :=
    (length uncharged).field.smooth.contDiffAt ((admissible_open _).mem_nhds hz)
  have hl := hc.comp (t,z) contDiffAt_snd
  obtain ⟨hr,hi⟩ := forcing_contDiff S t hz
  exact ((contDiffAt_const.add (hl.mul hr)).prodMk (hl.mul hi)).contDiffWithinAt

def stateOf (Z : Test θ) : State :=
  (Z.a,⟨fun x => WithLp.toLp 2 (Z.b (pt x)),
    (PiLp.continuous_toLp 2 _).comp (Z.hb.continuous.comp continuous_pt)⟩)

theorem state_admissible (Z : Test θ) : stateOf Z ∈ admissible θ :=
  fun x => Z.sub_at (pt_dot_self x)

theorem interpolant_one : interpolant S 1 = initial S := by
  rw [interpolant,one_smul,add_sub_cancel]

/-- The operator at time one gives precisely the complex plus component
of the complete beam moment, ray by ray. -/
theorem matrixMoment_one (S : Layered) (Z : Test uncharged) (w : Angle) :
    (matrixMoment S 1 (stateOf Z)).1 (skyPt w) =
      (plus (S.toComplete.beam Z w).Tm).re ∧
    (matrixMoment S 1 (stateOf Z)).2 (skyPt w) =
      (plus (S.toComplete.beam Z w).Tm).im := by
  have h := state_admissible Z
  simp only [matrixMoment,realPart,imagPart,interpolant_one,one_smul,
    ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.mul_apply,
    ContinuousMap.one_apply,scaleLength,term,intercept,(length uncharged).field.eq _ h,
    (delay uncharged).field.eq _ h,(normalized Probe.trace (S : SkyInput).atlas).field.eq _ h,
    (normalized Probe.twist (S : SkyInput).atlas).field.eq _ h,S.Tm_re,S.Tm_im]
  exact ⟨rfl,rfl⟩

end

end NullPenrose.ShearedFit.RN.BanachFit
