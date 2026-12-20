module

public import NullPenrose.ShearedComplete.D3Homotopy
public import NullPenrose.ShearedComplete.FitEquation

/-!
# Fixed points of the full homotopy and the moment equations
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


open AngularRegularity NullPenrose.Potential.Schauder

variable (S : SkyInput) (t : ℝ) (z : State)

def shift : ℂ := ⟨offset z (realPart S t z), offset z (imagPart S t z)⟩

def initialAt (x : V3) : ℝ := mean S.u + t * (S.u x - mean S.u)

def divRhs (p : Arg) : ℝ :=
  2 * ((shift S t z).re * (1 / Lker uncharged z.1 (impact p)) -
    (initialAt S t p.1 - c uncharged z.1 (impact p) +
      t * Probe.trace.total S.atlas z.1 p))

def curlRhs (p : Arg) : ℝ :=
  2 * ((shift S t z).im * (1 / Lker uncharged z.1 (impact p)) -
    t * Probe.twist.total S.atlas z.1 p)

variable {z}

theorem source_value (hz : z ∈ admissible uncharged) (x : Sph) :
    (source S t z).1 x = divRhs S t z (Window.arg z x) ∧
      (source S t z).2 x = curlRhs S t z (Window.arg z x) := by
  simp only [source,balance,realPart,imagPart,interpolant,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    term,intercept,invLength,(normalized Probe.trace S.atlas).field.eq _ hz,
    (normalized Probe.twist S.atlas).field.eq _ hz,(delay uncharged).field.eq _ hz,
    (inverse uncharged).field.eq _ hz]
  exact ⟨rfl,rfl⟩

theorem rhs_regular {p : Arg} (hp : Sub uncharged z.1 (impact p)) :
    ContDiffAt ℝ 2 (divRhs S t z) p ∧ ContDiffAt ℝ 2 (curlRhs S t z) p := by
  have hu : ContDiff ℝ 2 (initialAt S t) :=
    contDiff_const.add (contDiff_const.mul (S.delay.sub contDiff_const))
  have hT (P : Probe) : ContDiffAt ℝ 2 (P.total S.atlas z.1) p :=
    (P.joint_total S.atlas hp).comp (f := fun q => (z.1,q)) p
      (contDiffAt_const.prodMk contDiffAt_id)
  have hc : ContDiffAt ℝ 2 (fun q => c uncharged z.1 (impact q)) p := by
    simpa using c_impact (k := 2) hp
  have hl : ContDiffAt ℝ 2 (fun q => Lker uncharged z.1 (impact q)) p := by
    simpa using L_impact (k := 2) hp
  have hi : ContDiffAt ℝ 2 (fun q => 1 / Lker uncharged z.1 (impact q)) p :=
    contDiffAt_const.div hl hp.L_pos.ne'
  exact ⟨contDiffAt_const.mul ((contDiffAt_const.mul hi).sub
    (((hu.comp contDiff_fst).contDiffAt.sub hc).add (contDiffAt_const.mul (hT _)))),
    contDiffAt_const.mul ((contDiffAt_const.mul hi).sub (contDiffAt_const.mul (hT _)))⟩

theorem composed {f g h : SF} {Φ : Arg → ℝ} (he : z.2 = hodgeOp (f,g))
    (hr : ∀ x : Sph, ContDiffAt ℝ 2 Φ (Window.arg z x))
    (hm : ∀ x : Sph, h x = Φ (Window.arg z x)) : Composed f g h := by
  have ha : Continuous (Window.arg z) :=
    continuous_pt.prodMk ((PiLp.continuous_ofLp 2 _).comp z.2.continuous)
  obtain ⟨Ψ,hΨ,h₀⟩ := AngularRegularity.extension (Φ := Φ) (n := 2) (isCompact_range ha)
    (by rintro _ ⟨x,rfl⟩; simpa using hr x)
  refine composed_of_hodge (Ψ := fun p => Ψ (WithLp.ofLp p.1, WithLp.ofLp p.2)) ?_ ?_
  · have hh : ContDiff ℝ 2 Ψ := by simpa using hΨ
    exact hh.comp ((PiLp.contDiff_ofLp.comp contDiff_fst).prodMk
      (PiLp.contDiff_ofLp.comp contDiff_snd))
  intro x
  rw [hm,← h₀ (mem_range_self x),Window.arg,he]

theorem scale_of_fixed (hf : hom S t z = z) : avg (intercept z) = mean S.u := by
  have hs : z.1 - avg (intercept z) + mean S.u = z.1 := congrArg Prod.fst hf
  linarith

/-- Elliptic bootstrap at a continuous fixed point gives an ambient C²
representative satisfying the two angular equations everywhere. -/
theorem regular_fixed (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    ∃ Z : Test uncharged, stateOf Z = z ∧ Source Z (source S t z).1 (source S t z).2 := by
  have he : z.2 = hodgeOp ((source S t z).1,(source S t z).2) := (congrArg Prod.snd hf).symm
  have hv := source_value S t hz
  have hr (x : Sph) := rhs_regular S t (z := z) (p := Window.arg z x) (hz x)
  obtain ⟨b,hb,ht,hy,hd,hc⟩ := hodge_bootstrap
    (composed he (fun x => (hr x).1) (fun x => (hv x).1))
    (composed he (fun x => (hr x).2) (fun x => (hv x).2))
  have ht' (x : Sph) : WithLp.toLp 2 (b (pt x)) = z.2 x := (hy x).trans (congrFun
    (congrArg (fun q : Fld => (q : Sph → Fit.E3)) he.symm) x)
  have hs (w : Angle) : sqS b w.1 w.2 < limit2 uncharged z.1 := by
    have h := (hz (skyPt w)).lt
    change (WithLp.ofLp (z.2 (skyPt w)) ⬝ᵥ WithLp.ofLp (z.2 (skyPt w))) < _ at h
    rw [← ht'] at h
    exact h
  let Z : Test uncharged := ⟨z.1,b,(hz north).ha,hb,ht,hs⟩
  refine ⟨Z,Prod.ext rfl (ContinuousMap.ext ht'),?_,?_⟩
  · intro w
    exact (hd w.1 w.2).trans (by rw [(source_mean S t hz).1,sub_zero])
  intro w
  exact (hc w.1 w.2).trans (by rw [(source_mean S t hz).2,sub_zero])

variable (Z : Test uncharged)

theorem source_formula :
    Formula 2 Z (source S t (stateOf Z)).1 ∧
      Formula 2 Z (source S t (stateOf Z)).2 := by
  have hr (x : V3) (hx : x ∈ S2) :=
    rhs_regular S t (z := stateOf Z) (p := (x,Z.b x)) (Z.sub_at hx)
  have hv := source_value S t (state_admissible Z)
  constructor
  · refine Formula.local_eq (Φ := divRhs S t (stateOf Z))
      (fun x hx => ?_) (fun x => (hv x).1)
    simpa using (hr x hx).1
  refine Formula.local_eq (Φ := curlRhs S t (stateOf Z))
    (fun x hx => ?_) (fun x => (hv x).2)
  simpa using (hr x hx).2

theorem vector_trace (f g : SF) (x : Sph) :
    WithLp.toLp 2 (vector f g (pt x)) = hodgeOp (f,g) x := by
  rw [hodgeOp_apply,← greenV_trace,← greenV_trace,vector,WithLp.toLp_add]
  rfl

theorem fixed_of_source (ha : avg (intercept (stateOf Z)) = mean S.u)
    (h : Source Z (source S t (stateOf Z)).1 (source S t (stateOf Z)).2) :
    hom S t (stateOf Z) = stateOf Z := by
  obtain ⟨hd,hc⟩ := source_formula S t Z
  refine Prod.ext (show (stateOf Z).1 - avg (intercept (stateOf Z)) + mean S.u =
    (stateOf Z).1 by rw [ha,sub_add_cancel]) (ContinuousMap.ext fun x => ?_)
  exact (vector_trace _ _ _).symm.trans (congrArg (WithLp.toLp 2)
    (h.unique hd.initial hc.initial _ (pt_dot_self x)).symm)

theorem fixed_iff (hz : z ∈ admissible uncharged) :
    hom S t z = z ↔ avg (intercept z) = mean S.u ∧
      ∃ Y : Test uncharged, stateOf Y = z ∧ Source Y (source S t z).1 (source S t z).2 := by
  refine ⟨fun hf => ⟨scale_of_fixed S t hf,regular_fixed S t hz hf⟩,?_⟩
  rintro ⟨ha,Y,rfl,hd⟩
  exact fixed_of_source S t Y ha hd

/-- Every continuous fixed field is C² with half-Hölder second
derivatives on the sphere. -/
theorem holder_fixed (hz : z ∈ admissible uncharged) (hf : hom S t z = z) :
    HolderField (vector (source S t z).1 (source S t z).2) ∧
      ∀ x : Sph, WithLp.toLp 2 (vector (source S t z).1 (source S t z).2 (pt x)) = z.2 x := by
  obtain ⟨Y,rfl,hY⟩ := regular_fixed S t hz hf
  obtain ⟨hd,hc⟩ := source_formula S t Y
  obtain ⟨hr,he⟩ := hY.holder hd hc
  exact ⟨hr,fun x => congrArg (WithLp.toLp 2) (he _ (pt_dot_self x)).symm⟩

theorem intercept_mean :
    avg (intercept (stateOf Z)) =
      ∫ w, c uncharged Z.a (Z.y (sky w)) ∂skyProb := by
  simp only [avg,intercept,(delay uncharged).field.eq _ (state_admissible Z)]
  rfl

theorem total_moment (S : Layered) (Z : Test uncharged) (w : Angle) :
    (S.toComplete.beam Z w).ζ.re = Lker uncharged Z.a (Z.y (sky w)) *
      (divF Z (skyPt w) / 2 + realPart S 1 (stateOf Z) (skyPt w)) ∧
    (S.toComplete.beam Z w).ζ.im = Lker uncharged Z.a (Z.y (sky w)) *
      (curlF Z (skyPt w) / 2 + imagPart S 1 (stateOf Z) (skyPt w)) := by
  obtain ⟨hd,hc⟩ := S.beam_moment Z w
  have hz := state_admissible Z
  simp only [hd,hc,realPart,imagPart,interpolant_one,one_smul,ContinuousMap.add_apply,
    ContinuousMap.sub_apply,intercept,term,(delay uncharged).field.eq _ hz,
    (normalized Probe.trace (S : SkyInput).atlas).field.eq _ hz,
    (normalized Probe.twist (S : SkyInput).atlas).field.eq _ hz,← (angular_source Z).divergence w,
    ← (angular_source Z).curl w]
  refine ⟨?_,rfl⟩
  rw [← add_assoc,← add_sub_assoc]
  rfl

private theorem moment_iff {w : Angle} {x y q : ℝ} :
    Lker uncharged Z.a (Z.y (sky w)) * (x / 2 + y) = q ↔
      x = 2 * (q * invLength (stateOf Z) (skyPt w) - y) := by
  have h : invLength (stateOf Z) (skyPt w) = 1 / Lker uncharged Z.a (Z.y (sky w)) :=
    (inverse uncharged).field.eq _ (state_admissible Z) _
  rw [h,mul_one_div, mul_comm, ← eq_div_iff (Z.domain w).L_pos.ne']
  constructor <;> intro he <;> linarith

private theorem forced_balance {q : ℝ} {f g : SF} (hz : z ∈ admissible uncharged)
    (hm : avg f = 0) (he : ∀ w : Angle, f (skyPt w) =
      2 * (q * invLength z (skyPt w) - g (skyPt w))) :
    q = offset z g ∧ f = (2 : ℝ) • balance z g := by
  have h : f = (2:ℝ) • (q • invLength z - g) := by
    ext x
    obtain ⟨w,rfl⟩ := exists_skyPt_eq x
    exact he w
  rw [h,avg_smul,avg_sub,avg_smul] at hm
  have hq : q = offset z g := (eq_div_iff (avg_pos hz).ne').mpr (by linarith)
  exact ⟨hq,by rw [h,hq,balance]⟩

theorem matched_fixed (S : Layered) (Z : Test uncharged) {ζ : ℂ} (hm : S.toComplete.Matched Z ζ) :
    hom S 1 (stateOf Z) = stateOf Z ∧ ζ = shift S 1 (stateOf Z) := by
  have hz := state_admissible Z
  have he (w : Angle) := total_moment S Z w
  obtain ⟨hr,hd⟩ := forced_balance (g := realPart S 1 (stateOf Z)) (q := ζ.re)
    hz (angular_source Z).averages.1 fun w =>
      (moment_iff Z (w := w)).mp ((he w).1.symm.trans (congrArg Complex.re (hm.plus w)))
  obtain ⟨hi,hc⟩ := forced_balance (g := imagPart S 1 (stateOf Z)) (q := ζ.im)
    hz (angular_source Z).averages.2 fun w =>
      (moment_iff Z (w := w)).mp ((he w).2.symm.trans (congrArg Complex.im (hm.plus w)))
  refine ⟨fixed_of_source S 1 Z ((intercept_mean Z).trans hm.fit) ?_,Complex.ext hr hi⟩
  unfold source
  rw [← hd,← hc]
  exact angular_source Z

/-- Exact characterization at time one. Every admissible continuous
fixed point is realized by a matched test field and conversely. -/
theorem fixed_iff_matched (S : Layered) (hz : z ∈ admissible uncharged) :
    hom S 1 z = z ↔
      ∃ Y : Test uncharged, stateOf Y = z ∧ S.toComplete.Matched Y (shift S 1 z) := by
  constructor
  · intro hf
    obtain ⟨ha,Y,rfl,hs⟩ := (fixed_iff S 1 hz).mp hf
    refine ⟨Y,rfl,((intercept_mean Y).symm.trans ha),fun w => ?_⟩
    obtain ⟨hd,hc⟩ := total_moment S Y w
    refine Complex.ext (hd.trans ((moment_iff Y (w := w)).mpr ?_))
      (hc.trans ((moment_iff Y (w := w)).mpr ?_))
    · exact ((angular_source Y).divergence w).symm.trans (hs.divergence w)
    exact ((angular_source Y).curl w).symm.trans (hs.curl w)
  rintro ⟨Y,rfl,hm⟩
  exact (matched_fixed S Y hm).1

theorem endpoint (S : Layered) : ∃ z ∈ admissible uncharged, hom S 1 z = z := by
  obtain ⟨Y,ζ,h⟩ := S.fit
  exact ⟨stateOf Y,state_admissible Y,(matched_fixed S Y h).1⟩

end

end NullPenrose.ShearedFit.RN.BanachFit
