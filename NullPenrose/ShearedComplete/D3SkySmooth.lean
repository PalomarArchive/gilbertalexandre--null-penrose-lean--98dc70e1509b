module

public import NullPenrose.ShearedComplete.D3SkyFit

/-!
# Smooth sky fits at every homotopy parameter

The moving-interface moment formulas imply smoothness for every
fixed point on the full subcritical domain of a smooth D2 datum.
The original moment condition is recovered at the terminal parameter.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

open AngularRegularity

variable {S : D2.Datum} (t : ℝ) {z : State}

/-- All-order local formulas remain valid along the complete
interpolation. The moving interface is treated before differentiation. -/
theorem smooth_formula (h : S.Smooth) (Y : Test uncharged) (n : ℕ) :
    Formula n Y (source S.layered t (stateOf Y)).1 ∧
    Formula n Y (source S.layered t (stateOf Y)).2 := by
  obtain ⟨R,hr⟩ := S.maximal_time
  let u (x : V3) := mean S.u + t * (S.delayField x - mean S.u)
  let ζ := shift S.layered t (stateOf Y)
  let P (p : Arg) := 2 * (ζ.re * (1/Lker uncharged Y.a (impact p)) -
    (u p.1 - c uncharged Y.a (impact p) + t * S.moment Probe.trace Y.a R p))
  let Q (p : Arg) := 2 * (ζ.im * (1/Lker uncharged Y.a (impact p)) -
    t * S.moment Probe.twist Y.a R p)
  have hq (x : V3) (hx : x ∈ S2) : Sub uncharged Y.a (impact (x,Y.b x)) := Y.sub_at hx
  have hl (x : V3) (hx : x ∈ S2) : ContDiffAt ℝ n
      (fun p : Arg => 1/Lker uncharged Y.a (impact p)) (x,Y.b x) :=
    contDiffAt_const.div (L_impact (hq x hx)) (hq x hx).L_pos.ne'
  have he := source_value S.layered t (state_admissible Y)
  constructor
  · refine Formula.local_eq (Φ := P) (fun x hx => ?_) (fun x => ?_)
    · obtain ⟨hd,hf,_⟩ := h.coefficients (Z := Y) hr n x hx
      have hu : ContDiffAt ℝ n u x :=
        contDiffAt_const.add (contDiffAt_const.mul (hd.sub contDiffAt_const))
      exact contDiffAt_const.mul ((contDiffAt_const.mul (hl x hx)).sub
        (((hu.comp _ contDiffAt_fst).sub (c_impact (hq x hx))).add
          (contDiffAt_const.mul hf)))
    rw [(he x).1]
    dsimp only [P,u]
    have hx := pt_dot_self x
    rw [S.delayField_eq hx,S.moment_eq Probe.trace (hq _ hx) hx (hr _ hx)]
    rfl
  refine Formula.local_eq (Φ := Q) (fun x hx => ?_) (fun x => ?_)
  · obtain ⟨_,_,hg⟩ := h.coefficients (Z := Y) hr n x hx
    exact contDiffAt_const.mul ((contDiffAt_const.mul (hl x hx)).sub
      (contDiffAt_const.mul hg))
  rw [(he x).2]
  dsimp only [Q]
  have hx := pt_dot_self x
  rw [S.moment_eq Probe.twist (hq _ hx) hx (hr _ hx)]
  rfl

/-- Every continuous fixed point on the original open region has a
smooth tangential representative, at all homotopy parameters. -/
theorem smooth_fixed (h : S.Smooth) (hz : z ∈ admissible uncharged)
    (hf : hom S.layered t z = z) :
    ∃ Y : Test uncharged, stateOf Y = z ∧ ContDiff ℝ (⊤ : ℕ∞) Y.b ∧
      Source Y (source S.layered t z).1 (source S.layered t z).2 := by
  obtain ⟨W,rfl,hw⟩ := regular_fixed S.layered t hz hf
  have hd := smooth_formula t h W
  obtain ⟨hb,he⟩ := hw.smooth (fun n => (hd n).1) (fun n => (hd n).2)
  let Y := replace W _ (hb.of_le (by norm_num)) he
  have hy : stateOf Y = stateOf W := by
    refine Prod.ext rfl (ContinuousMap.ext fun x => ?_)
    exact congrArg (WithLp.toLp 2) (he _ (pt_dot_self x)).symm

  have hE (w : Angle) := vector_equations (hd 2).1.initial (hd 2).2.initial w.1 w.2
  refine ⟨Y,hy,hb,fun w => ?_,fun w => ?_⟩
  · exact (hE w).1.trans (by rw [hw.averages.1,sub_zero])
  exact (hE w).2.trans (by rw [hw.averages.2,sub_zero])

/-- The fixed points at time one are exactly the smooth solutions
of the original moment equations in the physical data. -/
theorem fixed_iff_smooth (h : S.Smooth) (hz : z ∈ admissible uncharged) :
    hom S.layered 1 z = z ↔
    ∃ Y : Test uncharged, stateOf Y = z ∧ ContDiff ℝ (⊤ : ℕ∞) Y.b ∧
      S.complete.Matched Y (shift S.layered 1 z) := by
  refine ⟨fun hf => ?_,?_⟩
  · obtain ⟨Y,hy,hb,_⟩ := smooth_fixed 1 h hz hf
    obtain ⟨W,hw,hm⟩ := (fixed_iff_matched S.layered hz).mp hf
    refine ⟨Y,hy,hb,same_fit hm ?_ (congrArg Prod.fst (hw.trans hy.symm))⟩
    intro x hx
    obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hx
    exact congrArg (fun v : State => WithLp.ofLp (v.2 (skyPt (θ,φ)))) (hw.trans hy.symm)
  rintro ⟨Y,hy,_,hm⟩
  exact (fixed_iff_matched S.layered hz).mpr ⟨Y,hy,hm⟩

/-- The same bounded convex region works throughout the continuation,
and each continuous fixed point has a smooth representative. At the
endpoint this is a fit for the original physical field. -/
theorem smooth_continuation (h : S.Smooth) :
    ∃ O : Set State, IsOpen O ∧ Bornology.IsBounded O ∧ Convex ℝ O ∧
      center S.layered ∈ O ∧ closure O ⊆ admissible uncharged ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        Degree.IsCompactMapOn (hom S.layered t) (closure O) ∧
        Degree.IsEssential O (hom S.layered t) ∧
        ∃ Y : Test uncharged, stateOf Y ∈ O ∧ ContDiff ℝ (⊤ : ℕ∞) Y.b ∧
          hom S.layered t (stateOf Y) = stateOf Y) ∧
      ∃ Y : Test uncharged, stateOf Y ∈ O ∧ ContDiff ℝ (⊤ : ℕ∞) Y.b ∧
        S.complete.Matched Y (shift S.layered 1 (stateOf Y)) := by
  obtain ⟨O,ho,hb,hc,hi,hs,he⟩ := essential S.layered
  refine ⟨O,ho,hb,hc,hi,hs,?_,?_⟩
  · intro t ht
    obtain ⟨hm,hE⟩ := he t ht
    obtain ⟨z,hz,hf⟩ := hE.exists_fixedPoint hm
    obtain ⟨Y,hy,hd,_⟩ := smooth_fixed t h (hs (subset_closure hz)) hf
    exact ⟨hm,hE,Y,hy.symm ▸ hz,hd,by rwa [hy]⟩
  obtain ⟨hm,hE⟩ := he 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨z,hz,hf⟩ := hE.exists_fixedPoint hm
  obtain ⟨Y,hy,hd,ha⟩ := (fixed_iff_smooth h (hs (subset_closure hz))).mp hf
  exact ⟨Y,hy.symm ▸ hz,hd,by rwa [hy]⟩

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
