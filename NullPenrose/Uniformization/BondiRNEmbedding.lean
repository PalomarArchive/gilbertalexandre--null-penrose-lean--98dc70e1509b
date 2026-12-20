module

public import NullPenrose.Uniformization.BondiRNSheet

/-!
# Global embedding of the reconstructed Bondi sheet

The areal sections are diffeomorphic skies. Their radius increases
strictly on every ray. A compact set of spacetime coordinates bounds
the radius, and the travel-time integral then bounds affine time
uniformly over the sky. Thus the immersion is proper and embedded.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open Topology NullPenrose.SphereGreenOperator

def chartDomain : Set (ℝ × V3) := Ici 0 ×ˢ S2

def immersionMap (Z : Test θ) (p : V3 → ℝ) (x : chartDomain) :=
  sheet Z p x.1.1 x.1.2

lemma ray_domain (Z : Test θ) {x : V3} (hx : x ∈ S2) : Sub θ Z.a (Z.y x) := by
  obtain ⟨u,v,rfl⟩ := exists_nVec_eq hx
  exact Z.domain (u,v)

lemma direction_bijective (h : Realized S Z) (hr : Z.a ≤ r) :
    BijOn (direction Z r) S2 S2 := by
  obtain ⟨φ,_,_,he,_⟩ := (h.diffeo hr).inverse
  refine ⟨fun _ hx => direction_unit Z r hx,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨x,rfl⟩ := Sky.point_of_unit hx
    obtain ⟨y,rfl⟩ := Sky.point_of_unit hy
    rw [←he,←he] at hxy
    have hi : φ x = φ y := by
      apply Subtype.ext
      apply WithLp.ofLp_injective
      exact hxy
    exact congrArg pt (φ.injective hi)
  intro y hy
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hy
  exact ⟨pt (φ.symm x),pt_dot_self _,by rw [←he,Homeomorph.apply_symm_apply]⟩

def travelTime (Z : Test θ) (z : ℝ × V3) := travel θ Z.a (Z.y z.2) z.1

lemma travel_continuous (Z : Test θ) :
    ContinuousOn (travelTime Z) (Ici Z.a ×ˢ S2) := by
  rintro ⟨r,x⟩ ⟨hr,hx⟩
  have h := (ray_domain Z hx).range
  have hz : Continuous (fun z : ℝ × V3 => (Z.a,Z.y z.2,z.1)) :=
    continuous_const.prodMk (((Z.hb.continuous.dotProduct Z.hb.continuous).comp
      continuous_snd).prodMk continuous_fst)
  exact (((h.smooth_travel (h.left.le.trans hr)).continuousAt.comp
    (x := (r,x)) hz.continuousAt)).continuousWithinAt

variable {p : V3 → ℝ}

lemma immersion_continuous (hp : Generates Z p) : Continuous (immersionMap Z p) :=
  continuous_iff_continuousAt.mpr fun x =>
    (sheet_smooth hp x.property.2 x.property.1).continuousAt.comp
      (f := Subtype.val) continuous_subtype_val.continuousAt

lemma immersion_injective (h : Realized S Z) (p : V3 → ℝ) :
    Function.Injective (immersionMap Z p) := by
  rintro ⟨⟨s,x⟩,hs,hx⟩ ⟨⟨t,y⟩,ht,hy⟩ he
  have hr : Z.radius s x = Z.radius t y := congrArg (fun X => X.2.1) he
  have hd : direction Z (Z.radius s x) x = direction Z (Z.radius t y) y :=
    congrArg (fun X => X.2.2) he
  rw [←hr] at hd
  have h₀ := ray_domain Z hx
  have hxy := (direction_bijective h (h₀.ge hs)).injOn hx hy hd
  change x = y at hxy
  subst y
  have hs' := (h₀.spec (s := s) hs).2
  have ht' := (h₀.spec (s := t) ht).2
  have hst : s = t := hs'.symm.trans ((congrArg (travel θ Z.a (Z.y x)) hr).trans ht')
  subst t
  rfl

lemma proper_immersion (hp : Generates Z p) : IsProperMap (immersionMap Z p) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨immersion_continuous hp,fun K hK => ?_⟩
  obtain ⟨r,hr⟩ := hK.bddAbove_image (continuous_snd.fst.continuousOn)
  have hk := (isCompact_Icc (a := Z.a) (b := r)).prod isCompact_S2
  obtain ⟨T,hT⟩ := hk.bddAbove_image
    ((travel_continuous Z).mono (prod_mono Icc_subset_Ici_self (Subset.refl _)))
  have hd : IsClosed chartDomain := isClosed_Ici.prod isCompact_S2.isClosed
  have hE := hd.isClosedEmbedding_subtypeVal
  have hI := hE.isCompact_preimage ((isCompact_Icc (a := 0) (b := T)).prod isCompact_S2)
  refine hI.of_isClosed_subset (hK.isClosed.preimage (immersion_continuous hp)) ?_
  rintro ⟨⟨s,x⟩,hs,hx⟩ hu
  have hx' := (ray_domain Z hx).spec (s := s) hs
  have hr' : Z.radius s x ≤ r := hr ⟨immersionMap Z p ⟨(s,x),hs,hx⟩,hu,rfl⟩
  exact ⟨⟨hs,hT ⟨(Z.radius s x,x),⟨⟨hx'.1,hr'⟩,hx⟩,hx'.2⟩⟩,hx⟩

theorem Sheet.embedded (h : Sheet S Z p) : IsClosedEmbedding (immersionMap Z p) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (immersion_continuous h.potential)
    (immersion_injective h.rows _) (proper_immersion h.potential).isClosedMap

theorem Sheet.global_graph (h : Sheet S Z p) (hr : Z.a ≤ r) {x : V3} (hx : x ∈ S2) :
    ∃! v : chartDomain, (immersionMap Z p v).2 = (r,x) := by
  obtain ⟨y,hy,hxy⟩ := (direction_bijective h.rows hr).surjOn hx
  let s := travel θ Z.a (Z.y y) r
  have hd := (ray_domain Z hy).range
  have h₀ : travel θ Z.a (Z.y y) Z.a = 0 := by simp [travel]
  have hs : 0 ≤ s := h₀.ge.trans (hd.mono.monotoneOn hd.left.le (hd.left.le.trans hr) hr)
  have he : Z.radius s y = r := hd.inverse (hd.left.trans_le hr)
  refine ⟨⟨(s,y),hs,hy⟩,?_,?_⟩
  · change (Z.radius s y,direction Z (Z.radius s y) y) = _
    rw [he,hxy]
  rintro ⟨⟨t,z⟩,ht,hz⟩ hf
  have ht' : Z.radius t z = r := congrArg Prod.fst hf
  have hz' : direction Z (Z.radius t z) z = x := congrArg Prod.snd hf
  rw [ht'] at hz'
  have hi : z = y := (direction_bijective h.rows hr).injOn hz hy (hz'.trans hxy.symm)
  subst z
  have ht'' := ((ray_domain Z hy).spec (s := t) ht).2
  rw [show R θ Z.a (Z.y y) t = r from ht'] at ht''
  exact Subtype.ext (Prod.ext ht''.symm rfl)

end Exterior

end NullPenrose.ShearedFit.RN
