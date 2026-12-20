module

public import NullPenrose.ShearedComplete.FitSplit

/-!
# # Smooth dependence of the infinite part of a fitted moment

The radial normalization keeps every sample on the sphere. Compactification
controls all parameter derivatives of the weights. The only large-time
hypotheses on a coframe perturbation are angular jet bounds.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace UniformJets

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma shift {K : Set X} {f : ℝ → X → Y} {R : ℝ}
    (h : UniformJets f K) (hr : 0 ≤ R) : UniformJets (fun t => f (t+R)) K := by
  intro n
  obtain ⟨C,hC⟩ := h n
  exact ⟨C,fun t ht => hC _ (add_pos_of_pos_of_nonneg ht hr)⟩

end UniformJets

namespace Probe

variable {K : Set Arg} {P : Probe} {a R : ℝ} {D : Base → Endo}

lemma uniform_coefficients (hK : IsCompact K) (hs : ∀ p ∈ K, Sub uncharged a (impact p)) :
    UniformJets (coefficients a) K := by
  refine (Compact.weights_uniform (G := Compact.first uncharged) hK hs
      (fun _ h => Compact.first_smooth_all h)).prodMk
    (Compact.weights_uniform (G := Compact.second uncharged) hK hs
      (fun _ h => Compact.second_smooth_all h)) ?_ ?_
  · intro t ht p hp
    exact ((smooth_coefficients (hs p hp) ht.le).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).fst
  intro t ht p hp
  exact ((smooth_coefficients (hs p hp) ht.le).comp p
    (contDiffAt_id.prodMk contDiffAt_const)).snd


lemma Smooth.bound (hP : P.Smooth) (hr : 0 ≤ R) (hK : IsCompact K)
    (hs : ∀ p ∈ K, Sub uncharged a (impact p)) (hx : ∀ p ∈ K, p.1 ⬝ᵥ p.1 ≠ 0)
    (hd : ∀ t ≥ R, ∀ x ∈ S2, ContDiffAt ℝ (⊤ : ℕ∞) D (t,x))
    (hb : UniformJets (fun t x => D (t+R,x)) S2) :
    UniformJets (fun t => P.atRay a D (t+R)) K := by
  let g : Arg → V3 := fun p => nrm p.1
  have hg (p) (hp : p ∈ K) : ContDiffAt ℝ (⊤ : ℕ∞) g p :=
    (contDiffAt_nrm (hx p hp)).comp p contDiffAt_fst
  have hm : MapsTo g K S2 := fun p hp => nrm_dot_self (hx p hp)
  have hD (t : ℝ) (ht : 0 < t) (x) (hy : x ∈ S2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y => D (t+R,y)) x :=
    (hd _ (le_add_of_nonneg_left ht.le) x hy).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hB := (UniformJets.static hK hg).comp_family (fun _ _ => hg) hb (fun _ _ => hm) hD
  have hprod := (UniformJets.static (g := id) hK (fun _ _ => contDiffAt_id)).prodMk hB
    (fun _ _ _ _ => contDiffAt_id) (fun t ht p hp =>
      (hD t ht _ (hm hp)).comp p (hg p hp))

  have hA (t) (ht : 0 < t) (p) (hp : p ∈ K) :
      ContDiffAt ℝ (⊤ : ℕ∞) (coefficients a (t+R)) p :=
    (smooth_coefficients (hs p hp) (add_nonneg ht.le hr)).comp p
      (contDiffAt_id.prodMk contDiffAt_const)
  have hB' (t) (ht : 0 < t) (p) (hp : p ∈ K) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q => (id q,D (t+R,g q))) p :=
    contDiffAt_id.prodMk ((hD t ht _ (hm hp)).comp p (hg p hp))
  exact (((uniform_coefficients hK hs).shift hr).prodMk hprod hA hB').comp_smooth
    (fun t ht p hp => (hA t ht p hp).prodMk (hB' t ht p hp)) hP.contraction


lemma Smooth.infinite {p : Arg} (hP : P.Smooth) (hr : 0 ≤ R)
    (hs : Sub uncharged a (impact p)) (hx : p.1 ⬝ᵥ p.1 ≠ 0)
    (hd : ∀ t ≥ R, ∀ x ∈ S2, ContDiffAt ℝ (⊤ : ℕ∞) D (t,x))
    (hb : UniformJets (fun t x => D (t+R,x)) S2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => ∫ t in Ioi (0:ℝ), P.density a D q (t+R)) p := by
  have hn : ∀ᶠ q : Arg in 𝓝 p, q.1 ⬝ᵥ q.1 ≠ 0 :=
    (contDiff_dot (n := 2) contDiff_fst contDiff_fst).continuous.continuousAt.eventually_ne hx
  obtain ⟨δ,hδ,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Term.subnear_fixed hs).and hn)
  have hu := hP.bound hr (isCompact_closedBall p δ)
    (fun _ h => (hK h).1) (fun _ h => (hK h).2) hd hb
  refine hu.smooth_weighted (w := fun t => 1 / (1+(t+R))^3)
    (Metric.closedBall_mem_nhds p hδ) ?_ ?_ ?_
  · intro q hq t ht
    exact (hP.atRay (hK hq).1 (add_nonneg ht.le hr) (hK hq).2
      (hd _ (le_add_of_nonneg_left ht.le) _ (nrm_dot_self (hK hq).2))).comp (t,q)
        (g := fun z : Arg × ℝ => P.atRay a D z.2 z.1)
        (f := fun z : ℝ × Arg => (z.2,z.1+R))
        (contDiffAt_snd.prodMk (contDiffAt_fst.add contDiffAt_const))

  · have hi := (FiniteInequality.integral_Ioi_shift_inv_pow 1
      (T := 0) (u := R+1) (by positivity)).1
    simpa only [show ∀ t, 1+(t+R) = t+(R+1) by intro; ring,show (1:ℕ)+2 = 3 by decide] using hi
  intro t ht
  fun_prop (disch := positivity)


def sliced (P : Probe) (a : ℝ) (T : V3 → ℝ) (F G : Base → Endo) (R : ℝ) (p : Arg) :=
  (∫ s in (0:ℝ)..T (nrm p.1), P.density a F p s) +
    (∫ s in T (nrm p.1)..R, P.density a G p s) +
    ∫ t in Ioi (0:ℝ), P.density a G p (t+R)

lemma Smooth.sliced {p : Arg} {T : V3 → ℝ} {F G : Base → Endo}
    (hP : P.Smooth) (hs : Sub uncharged a (impact p)) (hx : p.1 ∈ S2)
    (ht : 0 ≤ T p.1) (hr : ∀ x ∈ S2, T x ≤ R) (hT : ContDiffAt ℝ (⊤ : ℕ∞) T p.1)
    (hi : ∀ t ∈ Icc 0 (T p.1), ContDiffAt ℝ (⊤ : ℕ∞) F (t,p.1))
    (ho : ∀ x ∈ S2, ∀ t ≥ T x, ContDiffAt ℝ (⊤ : ℕ∞) G (t,x))
    (hb : UniformJets (fun t x => G (t+R,x)) S2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (P.sliced a T F G R) p := by
  have h0 : p.1 ⬝ᵥ p.1 ≠ 0 := by rw [show p.1 ⬝ᵥ p.1 = 1 from hx]; exact one_ne_zero
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Arg => T (nrm q.1)) p := by
    apply ContDiffAt.comp (g := T) (f := fun q : Arg => nrm q.1) p
    · rwa [nrm_of_unit hx]
    exact (contDiffAt_nrm h0).comp p contDiffAt_fst

  have hT' := hr _ hx
  refine ContDiffAt.add ((primitive_smooth_all (f := P.density a F) contDiffAt_const hg ?_).add
    (primitive_smooth_all (f := P.density a G) hg (B := fun _ => R) contDiffAt_const ?_))
    (hP.infinite (ht.trans hT') hs h0 (fun t h x hy => ho x hy t ((hr _ hy).trans h)) hb)
  · intro t hm
    rw [nrm_of_unit hx,uIcc_of_le ht] at hm
    apply hP.density hs hm.1 h0
    rw [nrm_of_unit hx]
    exact hi _ hm
  intro t hm
  rw [nrm_of_unit hx,uIcc_of_le hT'] at hm
  apply hP.density hs (ht.trans hm.1) h0
  rw [nrm_of_unit hx]
  exact ho _ hx _ hm.1


lemma sliced_eq {p : Arg} {T : V3 → ℝ} {F G : Base → Endo} (P : Probe)
    (hs : Sub uncharged a (impact p)) (hx : p.1 ∈ S2) (ht : 0 ≤ T p.1) (hr : T p.1 ≤ R)
    (A : Layers) (hi : ∀ t ∈ Ioc 0 (T p.1), A.perturbation t p.1 = F (t,p.1))
    (ho : ∀ t ∈ Ioi (T p.1), A.perturbation t p.1 = G (t,p.1)) :
    P.sliced a T F G R p = P.total A a p := by
  obtain ⟨hf,he⟩ := P.total_int A hs hx
  rw [sliced,nrm_of_unit hx]
  symm
  refine AngularRegularity.split ht hr hf he (mul_pos zero_lt_two hs.L_pos) ?_ ?_
  · intro t h
    rw [hi t h,P.weight_density hs h.1.le hx F]
  intro t h
  rw [ho t h,P.weight_density hs (ht.trans (le_of_lt h)) hx G]

end Probe

end RN


end

end NullPenrose.ShearedFit
