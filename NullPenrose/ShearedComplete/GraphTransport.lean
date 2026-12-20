module

public import NullPenrose.ShearedComplete.GraphCoframe

/-!
# Transport on a sheared cone with a graph break

The angular pairing splits into the divergence of the round continuation and the
divergence of an inner correction vanishing at the graph. The first is absolutely
integrable by the Schwarzschild kernel bounds. The second integrates by parts on the
moving interval. This gives the sky exchange with no assumed pairing identities.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.Characteristic.RotRay

namespace GraphCoframe

variable (G : GraphCoframe)

def correction (s : ℝ) (x : V3) : V3 :=
  (G.T x - s) • G.D s x (test G.a G.b (max s 0) x)

lemma inside {s : ℝ} (hs : 0 ≤ s) :
    (fun x => innerMap G.u G.T G.D s x (test G.a G.b s x)) =
      Zs G.a G.b G.u s + G.correction s := by
  funext x
  simp [innerMap, correction, max_eq_left hs, Zs, test, smul_smul, mul_comm]

lemma outside (s : ℝ) :
    (fun x => outerMap G.u s x (test G.a G.b s x)) =
      Zs G.a G.b G.u s := by
  funext x
  simp [outerMap, Zs, test, smul_smul, mul_comm]

lemma admissible (θ φ : ℝ) :
    G.U ∩ subcritical G.a G.b ∈ 𝓝 (nVec θ φ) :=
  inter_mem (G.hU _ _) (subcritical_nhds G.hb.continuous (G.aligned (θ,φ)).hy)

lemma regular : Regular (G.U ∩ subcritical G.a G.b) G.correction :=
  ((G.hD.mono inter_subset_left).apply
    ((regular_test G.ha G.hb1).mono inter_subset_right)).weight G.hT

lemma correction_tan (s : ℝ) (hs : 0 ≤ s) (θ φ : ℝ) (ht : s ≤ G.T (nVec θ φ)) :
    G.correction s (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
  have hs' : s ≤ (G.ray (θ,φ)).X.T := by rw [G.graph]; exact ht
  have hz := (G.realize (θ,φ) s ⟨hs, hs'⟩).tangent 0
  have he := congrFun (G.inside hs) (nVec θ φ)
  simp only [Pi.add_apply] at he
  have hh := congrArg (fun y => y ⬝ᵥ nVec θ φ) he
  simp only [add_dotProduct] at hh
  rw [(G.aligned (θ,φ)).test_eq hs G.htan, map_smul, smul_dotProduct, hz, smul_zero] at hh
  have ht' : Zs G.a G.b G.u s (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
    rw [Zs, smul_dotProduct, G.htan _ (nVec_dot_self θ φ), smul_zero]
  rw [ht', zero_add] at hh
  exact hh.symm

lemma stokes :
    Integrable (fun ω : ℝ × ℝ =>
      ∫ s in (0:ℝ)..G.T (nVec ω.1 ω.2), divZS G.correction s ω) skyProb ∧
    (∫ ω : ℝ × ℝ, (∫ s in (0:ℝ)..G.T (nVec ω.1 ω.2), divZS G.correction s ω) ∂skyProb) = 0 :=
  moving_stokes G.admissible G.regular G.hT (fun θ φ => (G.hpos θ φ).le)
    (by simp [correction]) G.correction_tan

lemma realizes_outer (ω : ℝ × ℝ) {s : ℝ} (hs : (G.ray ω).X.T ≤ s) :
    Represents (ehat G.b ω.1 ω.2) (nVec ω.1 ω.2) (outerMap G.u s (nVec ω.1 ω.2))
      (frame (G.ray ω) s) := by
  rw [frame_tail _ hs, G.radius]
  constructor
  · rw [outerMap, block_smul, block_id]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj]
  · intro i
    simp only [outerMap, smul_apply, ContinuousLinearMap.id_apply, smul_dotProduct,
      dotProduct_comm (nVec ω.1 ω.2), ehat_tan, smul_zero]
  · intro i
    simp only [outerMap, smul_apply, ContinuousLinearMap.id_apply, smul_dotProduct,
      ehat_tan, smul_zero]

/-- The round continuation, plus the inner divergence only up to the actual break. -/
def change (ω : ℝ × ℝ) : ℝ → ℝ :=
  (Iic (G.ray ω).X.T).indicator (fun s => divZS G.correction s ω)

lemma split (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    xLie (G.ray ω) (G.d ω) s + (G.ray ω).linI s =
      divZ G.a G.b G.u s ω.1 ω.2 + G.change ω s := by
  have hround := divD_Zs G.ha G.hb1 G.hu hs G.htan
    (fun θ φ => (G.aligned (θ,φ)).hy) ω.1 ω.2
  have h : xLie (G.ray ω) (G.d ω) s =
      (G.ray ω).d * k (G.ray ω).a ((G.ray ω).R s) * L (G.d ω s) 0 := rfl
  rcases le_or_gt s (G.ray ω).X.T with ht|ht
  · have hL := leibniz (G.aligned ω) hs G.hb1 G.htan
      (G.din s (mem_of_mem_nhds (G.hU ω.1 ω.2))).differentiableAt (G.realize ω s ⟨hs, ht⟩)
    rw [change, indicator_of_mem (show s ∈ Iic (G.ray ω).X.T from ht), h, d, ite_eq_left ht]
    change xLie (G.ray ω) (G.innerJet ω) s + _ = _
    refine hL.symm.trans ?_
    rw [← hround]
    have hd := differentiableAt_Zs G.ha G.hb1 G.hu hs (G.aligned ω).hy
    have hc := G.regular.diff s _ (mem_of_mem_nhds (G.admissible ω.1 ω.2))
    simp only [divZS, divD, G.inside hs, fderiv_add hd hc, add_apply, add_dotProduct]
    ring
  · have hL := leibniz (G.aligned ω) hs G.hb1 G.htan G.dout.differentiableAt
      (G.realizes_outer ω ht.le)
    rw [change, indicator_of_notMem (show s ∉ Iic (G.ray ω).X.T from ht.not_ge), h, d,
      ite_eq_right ht.not_ge, ← G.outerJet_eq ω s, add_zero]
    change xLie (G.ray ω) (fun t => jet (G.Uhat ω) (nVec ω.1 ω.2) (outerMap G.u t)) s + _ = _
    refine hL.symm.trans ?_
    rw [← hround]
    simp only [divZS, G.outside]

lemma change_integrable (ω : ℝ × ℝ) : IntegrableOn (G.change ω) (Ioi 0) := by
  have hd := G.regular.dslice (mem_of_mem_nhds (G.admissible ω.1 ω.2))
  have hc : Continuous fun s => divZS G.correction s ω :=
    ((hd.clm_apply continuous_const).dotProduct continuous_const).add
      ((hd.clm_apply continuous_const).dotProduct continuous_const)
  refine (integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet).mpr ?_
  rw [inter_comm, Ioi_inter_Iic]
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma change_integral (ω : ℝ × ℝ) :
    (∫ s in Ioi (0:ℝ), G.change ω s) =
      ∫ s in (0:ℝ)..G.T (nVec ω.1 ω.2), divZS G.correction s ω := by
  rw [change, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, G.graph,
    intervalIntegral.integral_of_le (G.hpos _ _).le]

lemma xLie_integrable (ω : ℝ × ℝ) :
    IntegrableOn (xLie (G.ray ω) (G.d ω)) (Ioi 0) := by
  let N := G.ray ω
  have ik : IntegrableOn (fun s => k N.a (N.R s)) (Ioi 0) := by
    refine (skyRay_isRound G.ha G.hsub G.upos ω).integrableOn_k.congr_fun ?_ measurableSet_Ioi
    intro s hs
    exact (G.aligned ω).kap_eq (le_of_lt hs)
  rw [← Ioc_union_Ioi_eq_Ioi N.X.hT.le]
  apply IntegrableOn.union
  · have hc : ContinuousOn (fun s => N.d * k N.a (N.R s) *
        (G.innerJet ω s 0 1 1 - G.innerJet ω s 1 1 0)) (Icc 0 N.X.T) :=
      (continuousOn_const.mul ((continuousOn_k N.hr).mono Icc_subset_Ici_self)).mul
        ((G.innerJet_cont ω 0 1 1).sub (G.innerJet_cont ω 1 1 0)).continuousOn
    refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro s hs
    rw [xLie, d, ite_eq_left hs.2]
    rfl
  · have hi : IntegrableOn
        (fun s => N.d * k N.a (N.R s) * L (G.outerJet ω) 0) (Ioi N.X.T) :=
      ((ik.mono_set (Ioi_subset_Ioi N.X.hT.le)).const_mul N.d).mul_const _
    refine hi.congr_fun ?_ measurableSet_Ioi
    intro s hs
    rw [xLie, d, ite_eq_right (show N.X.T < s from hs).not_ge]

/-- Pointwise integrated angular pairing. -/
lemma angular_integral (ω : ℝ × ℝ) :
    (∫ s in Ioi (0:ℝ), (xLie (G.ray ω) (G.d ω) s + (G.ray ω).linI s)) =
      (∫ s in Ioi (0:ℝ), divZ G.a G.b G.u s ω.1 ω.2) +
      ∫ s in (0:ℝ)..G.T (nVec ω.1 ω.2), divZS G.correction s ω := by
  have hi : IntegrableOn (fun s => divZ G.a G.b G.u s ω.1 ω.2) (Ioi 0) := by
    refine (((G.xLie_integrable ω).add (integrableOn_linI (G.ray ω))).sub
      (G.change_integrable ω)).congr_fun ?_ measurableSet_Ioi
    intro s hs
    simp only [Pi.add_apply, Pi.sub_apply, G.split ω (le_of_lt hs), add_sub_cancel_right]
  rw [← G.change_integral, ← integral_add hi (G.change_integrable ω)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hs => G.split ω (le_of_lt hs)

def paired (ω : ℝ × ℝ) : ℝ :=
  ∫ s in Ioi (0:ℝ), (xLie (G.ray ω) (G.d ω) s + (G.ray ω).linI s)

/-- The angular terms have zero sky mean on the moving one-break cone. -/
theorem pairing_zero : Integrable G.paired skyProb ∧ (∫ ω, G.paired ω ∂skyProb) = 0 := by
  have h := sky_pairing_zero G.ha G.hb1 G.hsub G.hu G.htan G.upos
  have k := G.stokes
  have h' : G.paired = fun ω : ℝ × ℝ =>
      (∫ s in Ioi (0:ℝ), divZ G.a G.b G.u s ω.1 ω.2) +
      ∫ s in (0:ℝ)..G.T (nVec ω.1 ω.2), divZS G.correction s ω :=
    funext (G.angular_integral)
  rw [h']
  exact ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2, add_zero]⟩

end GraphCoframe

end

end NullPenrose.Characteristic.Momentum
