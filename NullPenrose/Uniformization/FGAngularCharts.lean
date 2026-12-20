module

public import NullPenrose.Uniformization.FGAngularLimit
public import NullPenrose.Uniformization.FGClassicalAtlas

/-!
# Aligned cut charts and their differentiated limits

Use the cubic estimates for the uniformizing map to bound the components
of its tangent frame and their angular derivatives. In particular the sky
maps converge in both directions through the second angular derivative.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open NullPenrose.SphereGreenOperator
open NullPenrose.Uniformization.Bondi.AngularMeasure

namespace AngularFlow


def displacement (f : Diffeo) (i : J) (x : Sph) := f.F (pt x) i - pt x i

lemma angular_derivative (f : Diffeo) (x : Sph) (i j : J) :
    Angular.partialD (displacement f i) j x =
      fderiv ℝ f.F (pt x) (project (pt x) (basis j)) i -
      project (pt x) (basis j) i := by
  have he : Angular.extend (displacement f i) =
      coord i ∘ (f.F - id) ∘ radial ∘ ofLpL := rfl
  have hf := (f.diff x).hasFDerivAt.sub (hasFDerivAt_id (pt x))
  have hr := ((radial_smooth (v := pt x) (Schauder.sph_ne_zero x)).differentiableAt
    one_ne_zero).hasFDerivAt
  have h₁ : HasFDerivAt (f.F - id)
      (fderiv ℝ f.F (pt x) - ContinuousLinearMap.id ℝ V3) (radial (pt x)) := by
    rw [radial_pt]
    exact hf
  have h₂ := (coord i).hasFDerivAt.comp (x:Fit.E3)
    (h₁.comp (x:Fit.E3) (hr.comp (x:Fit.E3) ofLpL.hasFDerivAt))
  rw [Angular.partialD, he]
  erw [h₂.fderiv]
  rw [fderiv_radial_pt]
  rfl

lemma frame_entry (f : Diffeo) (x : Sph) (i j : J) :
    f.frame (pt x) (basis j) i = basis j i + Angular.partialD (displacement f i) j x +
      pt x j * displacement f i x := by
  rw [Diffeo.frame_apply,angular_derivative,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show pt x ⬝ᵥ basis j = pt x j by simp [basis]]
  conv_rhs =>
    rhs
    rw [displacement]
  simp only [project_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,basis,dotProduct_single,mul_one]
  ring

def extend (g : Sph → ℝ) := Angular.extend g ∘ lift

lemma extend_point (g : Sph → ℝ) (x : Sph) : extend g (pt x) = g x := by
  rw [extend,Function.comp_apply,lift_pt,Angular.extend_sph]

lemma along_classic {g : ℕ → Sph → ℝ} {r : ℕ → ℝ}
    (h : ∀ n, Classic halfExponent 1 (r n) (g n)) (hr : Tendsto r atTop (𝓝 0)) :
    Along (fun n => extend (g n)) (fun _ => 0) := by
  have hd (n : ℕ) (x : Sph) : DifferentiableAt ℝ (Angular.extend (g n)) (lift (pt x)) := by
    rw [lift_pt]
    exact ((h n).2.1.contDiffAt (Schauder.isOpen_ne_zero.mem_nhds
      (Schauder.sph_ne_zero x))).differentiableAt one_ne_zero
  refine ⟨fun n x => (hd n x).comp _ lift.differentiable.differentiableAt,
    fun _ => differentiableAt_const _,?_,?_⟩
  · intro ι l n x y hn _
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => by
      rw [extend_point]
      exact (h (n i)).1.1 _) (hr.comp hn)
  · intro ι l n x y v b hn _ hv _ _
    have hp (j : J) : Tendsto (fun i => Angular.partialD (g (n i)) j (x i)) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun i => ((h (n i)).2.2 j).1 _) (hr.comp hn))
    have hc (j : J) := (hp j).mul (((Angular.component j).continuous.tendsto _).comp
      ((lift.continuous.tendsto _).comp hv))
    have hs := tendsto_finsetSum Finset.univ (fun j _ => hc j)
    simp only [zero_mul,Finset.sum_const_zero] at hs
    rw [fderiv_const_apply,zero_apply]
    refine hs.congr (fun i => ?_)
    rw [extend,fderiv_comp _ (hd _ _) lift.differentiable.differentiableAt,
      ContinuousLinearMap.comp_apply,lift_pt,lift.fderiv]
    exact Angular.row_sum _ _

lemma Along.mul {a b : Field ℝ} {a₀ b₀ : V3 → ℝ} (h : Along a a₀) (g : Along b b₀) :
    Along (fun n p => a n p * b n p) (fun p => a₀ p * b₀ p) :=
  (h.prod g).smooth (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)

lemma asEnd_components (L : End3) : asEnd (fun i j => L (basis j) i) = L := by
  ext v i
  exact component_sum L v i

lemma from_classic {f : ℕ → Diffeo} {r : ℕ → ℝ}
    (h : ∀ n i, Classic halfExponent 2 (r n) (displacement (f n) i))
    (hr : Tendsto r atTop (𝓝 0)) : Converges f Diffeo.identity := by
  let d (n i) := displacement (f n) i
  have hd (i : J) : Along (fun n => extend (d n i)) (fun _ => 0) :=
    along_classic (fun n => (h n i).1) hr
  have hp (i j : J) : Along (fun n => extend (Angular.partialD (d n i) j)) (fun _ => 0) :=
    along_classic (fun n => (h n i).2.2 j) hr
  let M (n : ℕ) (p : V3) (i j : J) :=
    basis j i + extend (Angular.partialD (d n i) j) p + p j * extend (d n i) p
  let L (i j : J) := basis j i + 0 + (0 : ℝ)
  have ht : Along M (fun _ => L) := by
    refine Along.pi (fun i => Along.pi (fun j => ?_))
    have hc := Along.const (u₀ := fun _ => basis j i) (fun _ => contDiffAt_const)
    have hj := Along.const (u₀ := fun p => p j) (fun _ => (coord j).contDiff.contDiffAt)
    simpa only [M,L,mul_zero] using (hc.add (hp i j)).add (hj.mul (hd i))
  have hf : Along (fun n => (f n).frame) Diffeo.identity.frame := by
    refine (ht.smooth asEnd.contDiff).congr
      (fun n x => ((f n).frame_regular x).differentiableAt one_ne_zero)
      (fun x => (Diffeo.identity.frame_regular x).differentiableAt one_ne_zero) ?_ ?_
    · intro n x
      have hm : M n (pt x) = fun i j => (f n).frame (pt x) (basis j) i := by
        funext i j
        dsimp [M,d]
        rw [frame_entry,extend_point,extend_point]
      rw [Function.comp_apply,hm,asEnd_components]
    · intro x
      simp only [Function.comp_apply,L,add_zero,Diffeo.frame_identity]
      exact asEnd_components (ContinuousLinearMap.id ℝ V3)
  exact ⟨points_of_frames (f := f) (f₀ := Diffeo.identity) hf.value,hf⟩

lemma from_classic_eventually {f : ℕ → Diffeo} {r : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, ∀ i, Classic halfExponent 2 (r n) (displacement (f n) i))
    (hr : Tendsto r atTop (𝓝 0)) : Converges f Diffeo.identity := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let m (n : ℕ) := max n N
  have hm : ∀ᶠ n in atTop, m n = n :=
    (eventually_ge_atTop N).mono fun _ hn => max_eq_left hn
  have ha := from_classic (f := f ∘ m) (r := r ∘ m)
    (fun n => hN _ (le_max_right n N)) (hr.congr' (hm.mono fun _ hn => congrArg r hn.symm))
  have hf : Along (fun n => (f n).frame) Diffeo.identity.frame := by
    refine ⟨fun n x => ((f n).frame_regular x).differentiableAt one_ne_zero,
      ha.frame.diff₀,?_,?_⟩
    · intro ι l n x y hn hx
      refine (ha.frame.value hn hx).congr' ?_
      filter_upwards [hn.eventually hm] with i hi using by rw [Function.comp_apply,hi]
    · intro ι l n x y v b hn hx hv ht hb
      refine (ha.frame.tangent hn hx hv ht hb).congr' ?_
      filter_upwards [hn.eventually hm] with i hi using by rw [Function.comp_apply,hi]
  exact ⟨points_of_frames (f := f) (f₀ := Diffeo.identity) hf.value,hf⟩

end AngularFlow

open AngularFlow

namespace Data
namespace Atlas

variable {A : Data} {B : A.Atlas} {z : ℝ}

def Coordinates.diffeo (C : B.Coordinates z) : Diffeo :=
  ⟨B.angle z,C.F,C.G,fun x => (C.hF.smooth x).of_le (by norm_num),
    fun _ => (C.hG.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).contDiffAt,C.map,C.inv⟩

/-- Cubic control at the order needed for convergence of differentiated
angular area factors. -/
def AlignedJets (B : A.Atlas) : Prop :=
  ∃ M : ℝ, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ i, Classic halfExponent 2 (M * z ^ 3)
    (fun x => pt (B.angle z x) i - pt x i)

lemma converges {s : ℕ → ℝ} (h : B.AlignedJets) (hs : Tendsto s atTop (𝓝[>] 0))
    (C : ∀ n, B.Coordinates (s n)) : Converges (fun n => (C n).diffeo) Diffeo.identity := by
  obtain ⟨M,h⟩ := h
  refine from_classic_eventually (r := fun n => M * s n ^ 3) ?_ ?_
  · filter_upwards [hs.eventually h] with n hn i
    have he : displacement (C n).diffeo i = (fun x => pt (B.angle (s n) x) i - pt x i) := by
      funext x
      rw [displacement,Diffeo.f_eq]
      rfl
    rw [he]
    exact hn i
  · simpa using (hs.mono_right nhdsWithin_le_nhds).pow 3 |>.const_mul M

end Atlas

variable {A : Data}

/-- Choose the classical atlas with simultaneous control of the differential
of the angular area scale. -/
theorem atlas_controlled (hn : A.IsNull) : ∃ B : A.Atlas, B.Classical ∧ B.AlignedJets := by
  obtain ⟨Q,hQ,he⟩ := compact_expansion hn
  obtain ⟨C,hC,scale,angle,h⟩ :=
    AdS.aligned_fg_order 2 A.compact (wallEnd Q) (smooth_wallEnd_infty hQ)
      (he.mono fun t ht => ⟨A.compact_radial t,A.compact_symm t,ht⟩)
  let B : A.Atlas :=
    ⟨scale,angle,C,hC,h.mono fun _ ht => ⟨ht.1,ht.2.1,AdS.ConformalAt.basic ht.2.2.2.2⟩⟩
  refine ⟨B,?_,C,h.mono (fun _ ht i => (ht.2.2.2.1 i).1)⟩
  filter_upwards [h,regularCut hn,A.physical_compact] with t ht hr hg
  obtain ⟨F,hF,hφ,hq⟩ := ht.2.2.2.2
  obtain ⟨φ,G,hG,h₁,h₂⟩ := hF.inverse
  have hid : φ = angle t := by
    ext x i
    exact congrFun ((h₁ x).trans (hφ x).symm) i
  subst φ
  refine ⟨hr,F,G,hF,by simpa using hG,fun x => (hφ x).symm,fun y => (h₂ y).symm,?_⟩
  intro x u v hu hv
  rw [hg x u v hu hv,hq x u v hu hv,Atlas.radius,div_pow,mul_pow]
  change _ = A.L ^ 2 * (scale t (angle t x)) ^ 2 / t ^ 2 * _
  ring

end Data


end NullPenrose.Uniformization.FG
end
