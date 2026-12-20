module

public import NullPenrose.Characteristic.ReducedSymmetry
public import NullPenrose.Characteristic.ReducedPotential

/-!
# Global smoothness of the coefficients on the space of first jets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

namespace FirstJet

abbrev G (q : FirstJet) := q.2.1
abbrev I (q : FirstJet) := q.2.2.1
abbrev A (q : FirstJet) := q.2.2.2.1
abbrev dG (q : FirstJet) := q.2.2.2.2.1
abbrev dA (q : FirstJet) := q.2.2.2.2.2
abbrev F (q : FirstJet) := dA q - (dA q)ᵀ

abbrev Smooth (f : FirstJet → ℝ) := ContDiff ℝ ∞ f

lemma element {f : FirstJet → Mat} (hf : ContDiff ℝ ∞ f) (i j : Index) :
    Smooth (fun q => f q i j) := by
  let e : Mat →ₗ[ℝ] ℝ := {
    toFun := fun M => M i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact e.toContinuousLinearMap.contDiff.comp hf

lemma G_smooth (i j : Index) : Smooth (fun q => G q i j) :=
  element contDiff_snd.fst i j

lemma I_smooth (i j : Index) : Smooth (fun q => I q i j) :=
  element contDiff_snd.snd.fst i j

lemma A_smooth (i : Index) : Smooth (fun q => A q i) :=
  contDiff_pi.mp (contDiff_snd.snd.snd.fst : ContDiff ℝ ∞ A) i

lemma dG_smooth (k i j : Index) : Smooth (fun q => dG q k i j) :=
  element (contDiff_pi.mp (contDiff_snd.snd.snd.snd.fst : ContDiff ℝ ∞ dG) k) i j

lemma dA_smooth (i j : Index) : Smooth (fun q => dA q i j) :=
  element contDiff_snd.snd.snd.snd.snd i j

lemma F_smooth (i j : Index) : Smooth (fun q => F q i j) :=
  (dA_smooth i j).sub (dA_smooth j i)

lemma mul_smooth {M N : FirstJet → Mat} (hm : ∀ i j, Smooth (fun q => M q i j))
    (hn : ∀ i j, Smooth (fun q => N q i j)) (i j : Index) :
    Smooth (fun q => (M q * N q) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hm i k).mul (hn k j)

lemma dInv_smooth (x i j : Index) : Smooth (fun q => dInv (I q) (dG q) x i j) := by
  have hs := mul_smooth (M := I) (N := fun q => dG q x) I_smooth (dG_smooth x)
  exact (mul_smooth (M := fun q => I q * dG q x) (N := I) hs I_smooth i j).neg

lemma connection_smooth {M : FirstJet → Mat} (hm : ∀ i j, Smooth (fun q => M q i j))
    (k i j : Index) : Smooth (fun q => gamma (M q) (dG q) k i j) := by
  simp only [gamma, Matrix.of_apply]
  exact (ContDiff.sum (fun l _ => (hm k l).mul
    (((dG_smooth i l j).add (dG_smooth j l i)).sub (dG_smooth l i j)))).div_const 2

lemma gamma_smooth (k i j : Index) : Smooth (fun q => gamma (I q) (dG q) k i j) :=
  connection_smooth I_smooth k i j

lemma quadratic_smooth (i j : Index) :
    Smooth (fun q => quadratic (gamma (I q) (dG q)) i j) := by
  simp only [quadratic, Matrix.of_apply, RadialChart.contraction]
  exact ContDiff.sum fun k _ =>
    ((gamma_smooth k i j).mul (ContDiff.sum fun l _ => gamma_smooth l l k)).sub
      (ContDiff.sum fun l _ => (gamma_smooth k j l).mul (gamma_smooth l i k))

lemma ricci_smooth (i j : Index) :
    Smooth (fun q => ricciFirst (I q) (dG q) i j) := by
  have hv (x : Index) := connection_smooth (M := fun q => dInv (I q) (dG q) x) (dInv_smooth x)
  exact ((ContDiff.sum fun k _ => hv k k i j).sub (ContDiff.sum fun k _ => hv j k k i)).add
    (quadratic_smooth i j)

lemma stress_smooth (i j : Index) :
    Smooth (fun q => stressFirst (G q) (I q) (F q) i j) := by
  have hFI := mul_smooth (M := F) (N := I) F_smooth I_smooth
  have hIF := mul_smooth (M := I) (N := F) I_smooth F_smooth
  have hFIF := mul_smooth (M := fun q => F q * I q) (N := fun q => (F q)ᵀ) hFI
    (fun k l => F_smooth l k)
  have hIFI := mul_smooth (M := fun q => I q * F q) (N := fun q => (I q)ᵀ) hIF
    (fun k l => I_smooth l k)
  simp only [stressFirst, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  exact contDiff_const.mul ((hFIF i j).sub (((ContDiff.sum fun k _ =>
    ContDiff.sum fun l _ => (F_smooth k l).mul (hIFI k l)).div_const 4).mul (G_smooth i j)))

lemma maxwell_smooth (i : Index) :
    Smooth (fun q => maxwellFirst (I q) (dG q) (F q) i) := by
  unfold maxwellFirst
  exact ContDiff.sum fun x _ => ContDiff.sum fun y _ => (I_smooth x y).mul
    (ContDiff.sum fun m _ => ((gamma_smooth m x y).mul (F_smooth m i)).add
      ((gamma_smooth m x i).mul (F_smooth y m)))

variable (B : GaugeData)

lemma background (m k l : Index) : Smooth (fun q => B.D q.1 m k l) :=
  (B.hD m k l).comp contDiff_fst

lemma background_pd (x m k l : Index) :
    Smooth (fun q => pd x (fun z => B.D z m k l) q.1) :=
  (pd_smooth (B.hD m k l) x).comp contDiff_fst

lemma Dg_smooth (k l i : Index) : Smooth (fun q => B.Dg q.1 (G q) (dG q) k l i) := by
  unfold Dg
  exact (dG_smooth k l i).sub (ContDiff.sum fun m _ =>
    ((background B m k l).mul (G_smooth m i)).add
      ((background B m k i).mul (G_smooth l m)))

lemma Da_smooth (k l : Index) : Smooth (fun q => B.Da q.1 (A q) (dA q) k l) := by
  unfold Da
  exact (dA_smooth k l).sub (ContDiff.sum fun m _ => (background B m k l).mul (A_smooth m))

lemma connectionG_smooth (x k l i : Index) :
    Smooth (fun q => B.connectionG q.1 (G q) (dG q) x k l i) := by
  unfold connectionG
  exact (ContDiff.sum fun m _ =>
    (((background_pd B x m k l).mul (G_smooth m i)).add
      ((background B m k l).mul (dG_smooth x m i))).add
      (((background_pd B x m k i).mul (G_smooth l m)).add
        ((background B m k i).mul (dG_smooth x l m)))).neg

lemma connectionA_smooth (x k l : Index) :
    Smooth (fun q => B.connectionA q.1 (A q) (dA q) x k l) := by
  unfold connectionA
  exact (ContDiff.sum fun m _ =>
    ((background_pd B x m k l).mul (A_smooth m)).add
      ((background B m k l).mul (dA_smooth x m))).neg

lemma waveGauge_smooth (i : Index) :
    Smooth (fun q => B.waveGauge q.1 (G q) (I q) (dG q) i) := by
  unfold waveGauge
  exact (ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    (I_smooth k l).mul ((Dg_smooth B k l i).sub ((Dg_smooth B i k l).div_const 2))).sub
      ((contDiff_pi.mp B.hh i).comp contDiff_fst)

lemma lorenzGauge_smooth : Smooth (fun q => B.lorenzGauge q.1 (I q) (A q) (dA q)) := by
  unfold lorenzGauge
  exact (ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    (I_smooth k l).mul (Da_smooth B k l)).sub (B.hψ.comp contDiff_fst)

lemma waveFirst_smooth (x i : Index) :
    Smooth (fun q => B.waveFirst q.1 (G q) (I q) (dG q) x i) := by
  unfold waveFirst
  exact (ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    ((dInv_smooth x k l).mul ((Dg_smooth B k l i).sub ((Dg_smooth B i k l).div_const 2))).add
      ((I_smooth k l).mul ((connectionG_smooth B x k l i).sub
        ((connectionG_smooth B x i k l).div_const 2)))).sub
          ((pd_smooth (contDiff_pi.mp B.hh i) x).comp contDiff_fst)

lemma lorenzFirst_smooth (i : Index) :
    Smooth (fun q => B.lorenzFirst q.1 (I q) (A q) (dG q) (dA q) i) := by
  unfold lorenzFirst
  exact (ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    ((dInv_smooth i k l).mul (Da_smooth B k l)).add
      ((I_smooth k l).mul (connectionA_smooth B i k l))).sub
        ((pd_smooth B.hψ i).comp contDiff_fst)

lemma covFirst_smooth (i j : Index) :
    Smooth (fun q => B.covFirst q.1 (G q) (I q) (dG q) i j) := by
  unfold covFirst
  exact (waveFirst_smooth B i j).sub (ContDiff.sum fun k _ =>
    (gamma_smooth k i j).mul (waveGauge_smooth B k))

end FirstJet

open FirstJet

theorem rhsG_smooth (B : GaugeData) (ν : ℝ) (i j : Index) :
    ContDiff ℝ ∞ (fun q : FirstJet =>
      B.rhsG ν q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 i j) := by
  unfold rhsG
  exact ((contDiff_const.mul (((ricci_smooth i j).add
    (contDiff_const.mul (G_smooth i j))).sub (stress_smooth i j))).sub
      (covFirst_smooth B i j)).sub (covFirst_smooth B j i)

theorem rhsA_smooth (B : GaugeData) (i : Index) :
    ContDiff ℝ ∞ (fun q : FirstJet =>
      B.rhsA q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 i) :=
  (maxwell_smooth i).sub (lorenzFirst_smooth B i)

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
