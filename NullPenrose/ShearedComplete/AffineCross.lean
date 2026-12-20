module

public import NullPenrose.ShearedComplete.AffineSpin

/-!
# Angular forces of the sharp sheets in the induced metric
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


namespace AffineSphere

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

namespace Profile

variable (P : Profile)

lemma angular_div {b : Base → V3} (hb : ContDiff ℝ 1 b)
    {F : ℝ → ℝ} {s θ φ D : ℝ} (hf : DifferentiableAt ℝ F (nVec θ φ 2))
    (he : ∀ y ∈ S2, b (s,y) = F (y 2) • tproj y axis)
    (hd : HasDerivAt (fun x => (1-x^2)*F x) D (nVec θ φ 2)) :
    jdiv b s θ φ = D := by
  rw [jdiv_slice hb]
  apply axial_div _ hf he hd
  exact (hb.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero _

lemma lap (s θ φ : ℝ) (hs : s ∈ Ico 0 P.T) :
    jdiv P.physical.fitted.H s θ φ = lap7 P.δ P.ε s (nVec θ φ 2) := by
  have h := r6_ne_of P.scale (P.rpos (SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ) hs.1).ne'
  apply angular_div P.physical.fitted_smooth.H_C1 _ (fun _ hx => P.connection s hs hx)
    (hasDerivAt_lap6 h)
  unfold dlogr6
  fun_prop (disch := exact h)

lemma gauss (s θ φ : ℝ) (hs : s ∈ Ioo 0 P.T) :
    P.S.intrinsicGauss s θ φ = K7 P.δ P.ε s (nVec θ φ 2) := by
  rw [P.S.intrinsicGauss_eq P.family.convergence s θ φ hs]
  change (1 - jdiv P.physical.fitted.H s θ φ) / _ = _
  rw [P.lap s θ φ ⟨hs.1.le,hs.2⟩,P.S.q_volume _ (θ,φ) (Ioo_subset_Icc_self hs),P.volume]
  rfl

lemma divergence (s θ φ : ℝ) (hs : s ∈ Icc 0 P.T) :
    jdiv (P.S.rawJ P.W) s θ φ = divw7 P.δ P.ε s (nVec θ φ 2) := by
  have h := (P.rpos (SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ) hs.1).ne'
  have hg := P.S.smoothJ_near P.W (z := (s,nVec θ φ)) ⟨nVec_dot_self _ _,hs⟩
  have he : jdiv (P.S.rawJ P.W) s θ φ = jdiv (P.S.smoothJ P.W) s θ φ := by
    simp only [jdiv,hg.fderiv_eq]
  rw [he]
  refine angular_div (P.S.smoothJ_C1 P.W P.W_smooth) ?_ ?_ (seven_div P.scale h).2
  · have h' := r6_ne_of P.scale h
    unfold wx7 wx6 Zx6 dlogr6
    fun_prop (disch := first | exact h' | exact pow_ne_zero _ h')
  intro x hx
  rw [(P.S.smoothJ_near P.W (z:=(s,x)) ⟨hx,hs⟩).eq_of_nhds,P.J s hs hx]

lemma square (s : ℝ) (hs : s ∈ Icc 0 P.T) {x : V3} (hx : x ∈ S2) :
    P.S.rawJ P.W (s,x) ⬝ᵥ P.W (s,x) = wsq7 P.δ P.ε s (x 2) := by
  rw [P.J s hs hx,P.W_at hx hs]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,tproj,sub_dotProduct,
    dotProduct_comm axis x,height,show axis 2 = 1 from by simp [axis],wx7,wsq7,wsq6]
  ring

theorem cross (ν : ℝ) : P.S.Cross P.S.intrinsicGauss P.W 0 (P.p ν) ν := by
  intro s θ φ hs
  have hm := Ioo_subset_Icc_self hs
  have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 θ φ
  have ht : s ∈ Ioo 0 P.T := hs
  dsimp only [ScreenMetric.rawCross]
  rw [P.volume (θ,φ),P.gauss s θ φ ht,P.divergence s θ φ hm,P.square s hm hx]
  refine (seven_cross ν P.scale (P.rpos hx hm.1).ne').congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t h
  rw [P.volume (θ,φ), p, (P.germ (z:=(t,nVec θ φ)) ⟨hx,Ioo_subset_Icc_self h⟩).self_of_nhds]

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
