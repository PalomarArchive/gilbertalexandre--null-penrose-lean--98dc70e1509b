module

public import NullPenrose.ShearedComplete.MaxwellTilt

/-!
# The projected matter tensor on the closed slab
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix hiding gram
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

namespace Gauge

open Observer

open NullPenrose.ShearedFit.Tilt (gram gram_project)

open NullPenrose.ShearedFit.RN.Maxwell.Field

variable (S : Physical)
variable (D : Field)

variable (ω : Angle) {s : ℝ}

theorem condition_iff (hs : s ∈ Icc 0 (S.X ω).T) :
    let z := (s,n ω)
    D.matterDEC S ω s ↔
      condition (E (S.X ω) s) (project (axes ω) (D.t z)) (project (axes ω) (D.star S z))
        (components S.Jm ω s) ((S.X ω).j s) (S.e s (n ω)) (D.p z) (D.b z) := by
  dsimp only [matterDEC,normSq,sky,n,condition,remainingJ,matJ,components]
  rw [gram_project _ ω hs,gram_project _ ω hs,project_sub,project_smul,
    project_sub,project_smul,project_smul]

/-- On the open slab the geometric current agrees with the given one.
Extension of the energy bound to the endpoints uses continuity of the
geometric current. No continuity of the chosen ambient extension of the
mixed stress components is needed. -/
theorem condition_limit (h : D.Equations S) (hs : s ∈ Icc 0 (S.X ω).T) :
    let z := (s,n ω)
    condition (E (S.X ω) s) (project (axes ω) (D.t z)) (project (axes ω) (D.star S z))
      (project (axes ω) (S.J z)) ((S.X ω).j s) (S.e s (n ω)) (D.p z) (D.b z) := by
  let J₀ : Screen.Base → V3 := fun z =>
    S.J z - (2:ℝ) • (D.p z • D.t z - D.b z • D.star S z)
  let j₀ : Screen.Base → ℝ := fun z => S.j z - normSq S z (D.t z)
  let e₀ : Screen.Base → ℝ := fun z => S.e z.1 z.2 - (D.p z ^ 2 + D.b z ^ 2)
  have hN {F : Screen.Base → V3} (hF : Continuous F) : Continuous (fun z => normSq S z (F z)) :=
    ((S.hInv_C2.continuous.clm_apply hF).dotProduct hF).div S.q_C2.continuous
      (fun z => (S.q_pos z).ne')
  have ht := D.ht.continuous
  have hv := (D.smooth_star S).continuous
  have hk : Continuous J₀ :=
    S.J_cont.sub ((continuous_const (y := (2:ℝ))).smul ((D.hp.smul ht).sub (D.hb.smul hv)))
  have hj : Continuous j₀ := S.j_cont.sub (hN ht)
  have he : Continuous e₀ := S.he.sub ((D.hp.pow 2).add (D.hb.pow 2))
  have hc : Continuous (fun t : ℝ => (t,n ω)) := continuous_id.prodMk continuous_const
  have key (u : ℝ) (hu : u ∈ Icc 0 (S.X ω).T) :
      let z := (u,n ω)
      normSq S z (J₀ z) ≤ 4 * j₀ z * e₀ z ↔
      let v := matJ (project (axes ω) (D.t z)) (project (axes ω) (D.star S z))
        (project (axes ω) (S.J z)) (D.p z) (D.b z)
      gram (E (S.X ω) u) v v ≤
        4 * ((S.X ω).j u - gram (E (S.X ω) u) (project (axes ω) (D.t z))
          (project (axes ω) (D.t z))) * (S.e u (n ω) - (D.p z ^ 2 + D.b z ^ 2)) := by
    dsimp only [normSq,J₀,j₀,e₀,matJ,n]
    rw [gram_project _ ω hu,gram_project _ ω hu,S.j_eq ω hu,project_sub,project_smul,
      project_sub,project_smul,project_smul]
  have hin := (condition_iff S D ω hs).mp (h.dec ω s hs)
  refine ⟨hin.1,hin.2.1,(key s hs).mp ?_⟩
  rw [← closure_Ioo (S.X ω).hT.ne] at hs
  refine le_on_closure (fun t ht' => ?_) ((hN hk).comp hc).continuousOn
    ((((continuous_const (y := (4:ℝ))).mul hj).mul he).comp hc).continuousOn hs
  apply (key t (Ioo_subset_Icc_self ht')).mpr
  have hv' : project (axes ω) (S.J (t,n ω)) = components S.Jm ω t := S.J_eq ω ht'
  rw [hv']
  exact ((condition_iff S D ω (Ioo_subset_Icc_self ht')).mp
    (h.dec ω t (Ioo_subset_Icc_self ht'))).2.2

lemma drift_wedge {v : Screen.Base → V3} {b : V3} (hb : b ⬝ᵥ n ω = 0) (s : ℝ) :
    b ⬝ᵥ current v s (n ω) =
      wedge (project (axes ω) b) (project (axes ω) (v (s,n ω))) := by
  have h : Frame (axes ω 0) (axes ω 1) (n ω) := axes_frame ω
  change triple b _ (n ω) = _
  rw [h.triple_eq,dotProduct_comm (n ω) (axes ω 0),dotProduct_comm (n ω) (axes ω 1),
    h.hux,h.hvx,h.hxx,hb]
  simp only [wedge,project]
  ring

lemma electric_pairing (hs : s ∈ Icc 0 (S.X ω).T) (b : V3) :
    let z := (s,n ω)
    b ⬝ᵥ current (D.star S) s (n ω) / S.q z =
      gram (E (S.X ω) s) (project (axes ω) (D.t z)) (project (axes ω) b) := by
  dsimp only
  rw [D.raised S s (n_unit _),dotProduct_comm]
  exact gram_project S.toPolar ω hs _ _

lemma magnetic_pairing (hs : s ∈ Icc 0 (S.X ω).T) {b : V3} (hb : b ⬝ᵥ n ω = 0) :
    let z := (s,n ω)
    b ⬝ᵥ current D.t s (n ω) / S.q z =
      -gram (E (S.X ω) s) (project (axes ω) (D.star S z)) (project (axes ω) b) := by
  have he := D.project_star S ω hs
  have hq : S.q (s,n ω) = (E (S.X ω) s).det := S.q_det ω hs
  have hd := (det_E_pos (S.X ω) hs.1).ne'
  have hw := cofactor_wedge (E (S.X ω) s) (project (axes ω) b) (project (axes ω) (D.t (s,n ω)))
  dsimp only
  rw [drift_wedge ω hb,hq,gram]
  change P _ (project _ (D.star S (s,n ω))) = _ at he
  rw [he]
  field_simp
  simp only [wedge,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,n,sky] at hw ⊢
  linarith

end Gauge

end Maxwell

end RN


end

end NullPenrose.ShearedFit
