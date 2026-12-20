module

public import NullPenrose.Uniformization.GlobalOrbit

/-!
# Regular representatives of rotation-smooth Hilbert fields

A local Rodrigues section transfers scalar orbit differentiability
to pointwise differentiability of the actual representative. The
loss of two derivatives comes from the explicit L² evaluation formula.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



/-- The Rodrigues rotation away from the south pole. -/
def rod (v : V3) : End3 := columns (fun i => rodF v (basis i))

lemma rod_smooth {k : ℕ} {v : V3} (h : 1 + v 2 ≠ 0) :
    ContDiffAt ℝ k rod v := by
  apply columns.contDiff.contDiffAt.comp v
  refine contDiffAt_pi.mpr fun i => ?_
  have hs := contDiffAt_rodF (k := ↑k) (p := (v,basis i)) h
  simp only [WithTop.coe_natCast] at hs
  exact hs.comp v (f := fun z => (z,basis i)) (contDiffAt_id.prodMk contDiffAt_const)

lemma rod_sky {v : V3} (hv : v ⬝ᵥ v = 1) (h : 1 + v 2 ≠ 0) :
    ∃ Q : SkyRot, rod v = Q.R ∧ pt (Q.map north) = v := by
  obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hv
  refine ⟨chartRot θ φ, ?_,chartRot_north _ _⟩
  have he (u : V3) : rodF (nVec θ φ) u = (chartRot θ φ).R u := rodF_eq_rot h _
  simp only [rod,he,columns_eq]

lemma inv_dot (T : SkyRot) (u v : V3) : T.Rinv u ⬝ᵥ T.Rinv v = u ⬝ᵥ v := by
  rw [← T.hdot,T.hinv,T.hinv]

lemma inv_left (T : SkyRot) (u : V3) : T.Rinv (T.R u) = u := by
  apply sub_eq_zero.mp
  apply eq_zero_of_dot_self_le
  rw [← T.hdot,map_sub,T.hinv,sub_self,dotProduct_zero]


theorem local_section (k : ℕ) {x : V3} (hx : x ⬝ᵥ x ≠ 0) :
    ∃ A : V3 → End3, ContDiffAt ℝ k A x ∧
      ∀ᶠ y in 𝓝 x, ∃ T : SkyRot, A y = T.R ∧ T.map north = radialSph y := by
  obtain ⟨T,hT⟩ := exists_skyRot (radialSph x)
  let u := T.Rinv ∘ nrm
  have hu : u x = pt north := by
    rw [show u x = T.Rinv (nrm x) from rfl,← pt_radialSph hx,← hT,pt_map,inv_left]
  have h₀ : 1 + u x 2 ≠ 0 := by rw [hu,show pt north = ![0,0,1] from north_coe]; norm_num
  have hd : ContDiffAt ℝ k u x := T.Rinv.contDiff.contDiffAt.comp x (contDiffAt_nrm hx)
  refine ⟨fun y => T.R.comp (rod (u y)),
    contDiffAt_const.clm_comp ((rod_smooth h₀).comp x hd), ?_⟩
  have hn : ∀ᶠ y in 𝓝 x, 1 + u y 2 ≠ 0 :=
    ((continuous_const.add (continuous_apply 2)).continuousAt.comp
      (f := u) hd.continuousAt).eventually_ne h₀
  filter_upwards [hn,(contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_ne hx]
    with y hy hy'
  have h₁ : u y ⬝ᵥ u y = 1 := by simp only [u,comp_apply,inv_dot,nrm_dot_self hy']
  obtain ⟨Q,hQ,hp⟩ := rod_sky h₁ hy
  refine ⟨T.comp Q, by rw [hQ]; rfl, sph_ext ?_⟩
  change T.R (pt (Q.map north)) = _
  simp only [hp,u,comp_apply,T.hinv,pt_radialSph hy']

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ambient extension used for sphere fields. -/
def ambient (f : Sph → E) (x : V3) := cutoff x • f (radialSph x)

lemma ambient_pt (f : Sph → E) (x : Sph) : ambient f (pt x) = f x := by
  rw [ambient,cutoff_of_unit (ofLp_dot_self x),radialSph_pt,one_smul]

theorem ambient_smooth {k : ℕ} {f : Sph → E}
    (h : ∀ x : V3, x ⬝ᵥ x ≠ 0 → ContDiffAt ℝ k (fun y => f (radialSph y)) x) :
    ContDiff ℝ k (ambient f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ⬝ᵥ x = 0
  · have hl : x ⬝ᵥ x < 1/4 := by rw [hx]; norm_num
    refine contDiffAt_const (c := (0:E)).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_lt
      continuousAt_const hl] with y hy
    rw [ambient,cutoff,Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]
  exact contDiff_cutoff.contDiffAt.smul (h x hx)

theorem orbit_smooth {k : ℕ} {f : Sph → E} {G : End3 → E}
    (hG : ∀ T : SkyRot, ContDiffAt ℝ k G T.R)
    (he : ∀ T : SkyRot, f (T.map north) = G T.R) :
    ContDiff ℝ k (ambient f) := by
  apply ambient_smooth
  intro x hx
  obtain ⟨A,hA,ha⟩ := local_section k hx
  have h : ContDiffAt ℝ k G (A x) := by
    obtain ⟨T,hT,_⟩ := ha.self_of_nhds
    rw [hT]
    exact hG T
  refine (h.comp x hA).congr_of_eventuallyEq ?_
  filter_upwards [ha] with y hy
  obtain ⟨T,hT,hp⟩ := hy
  rw [comp_apply,hT,← hp,he]

/-- The identity change of labels. -/
def identity : SkyRot where
  R := ContinuousLinearMap.id ℝ V3
  Rinv := ContinuousLinearMap.id ℝ V3
  hdot _ _ := rfl
  hinv _ := rfl
  hmp := MeasurePreserving.id skyMeasure

lemma Orbit.id {f : Hilbert} {F : End3 → Hilbert} (h : Orbit f F) :
    F identity.R = f :=
  Lp.ext (h identity)

lemma Orbit.change {f : Hilbert} {F : End3 → Hilbert} (h : Orbit f F)
    {g : SF} (hg : incl g = f) (T : SkyRot) :
    incl (g.comp ⟨T.map,T.continuous_map⟩) = F T.R := by
  apply Lp.ext
  refine (incl_ae _).trans ?_
  subst f
  filter_upwards [T.hmp.quasiMeasurePreserving.ae (incl_ae g), h T] with x hx hy
  exact hx.symm.trans hy.symm

theorem Orbit.regular {f : Hilbert} {F : End3 → Hilbert} (h : Orbit f F) {k : ℕ}
    (hs : ∀ T : SkyRot, ContDiffAt ℝ (k+2 : ℕ) F T.R) :
    ∃ φ : V3 → ℝ, ContDiff ℝ k φ ∧ f =ᵐ[skyMeasure] φ ∘ pt := by
  have h₂ (T : SkyRot) : ContDiffAt ℝ 2 F T.R := (hs T).of_le (by
    exact_mod_cast (Nat.le_add_left 2 k))
  let g (T : SkyRot) := WeakLap.continuousValue (F T.R) (casimir F T.R)
  have h₀ (T : SkyRot) : incl (g T) = F T.R := (h.weakLap T h₂).representative
  have hi : incl (g identity) = f := (h₀ identity).trans h.id
  have he (T : SkyRot) : (g identity).comp ⟨T.map,T.continuous_map⟩ = g T := by
    let _ := sky_full
    apply ContinuousMap.toLp_injective skyMeasure (p := 2) (𝕜 := ℝ)
    exact (h.change hi T).trans (h₀ T).symm
  let G (A : End3) := ⟪F A, incl 1⟫ + ⟪casimir F A, logarithm north⟫
  have hd (T : SkyRot) : ContDiffAt ℝ k G T.R :=
    (((hs T).of_le (by exact_mod_cast (Nat.le_add_right k 2))).inner ℝ contDiffAt_const).add
      ((casimir_smooth (hs T)).inner ℝ contDiffAt_const)
  refine ⟨ambient (g identity), orbit_smooth hd (fun T => ?_), ?_⟩
  · exact DFunLike.congr_fun (he T) north
  rw [← hi]
  exact (incl_ae _).mono fun x hx => by rw [comp_apply,ambient_pt]; exact hx

end

end NullPenrose.Uniformization.Global
