module

public import NullPenrose.Restart.CornerStereoSources

/-!
# Extending the two gauge traces

Angular transition functions and their Jacobians are independent of the null
coordinates. Inclusion-exclusion extends the traces, retaining the covector
and scalar transformation laws wherever the two angular charts overlap.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


/-- Reset the two null parameters without changing the angular point. -/
def retime (s t : ℝ) (p : Spacetime) : Spacetime := ![s,t,p 2,p 3]

theorem retime_domain (h : p ∈ domain i j) (s t : ℝ) : retime s t p ∈ domain i j := by
  have he : (fromChart (retime s t p)).2.2 = (fromChart p).2.2 := by
    ext a
    fin_cases a <;> rfl
  simpa only [domain,mem_ofPred_eq,he] using h

theorem retime_Φ (i j : Bool) (s t : ℝ) (p : Spacetime) :
    Φ i j (retime s t p) = retime s t (Φ i j p) := by
  ext a
  fin_cases a <;> rfl

theorem translate_Φ (i j : Bool) (s t : ℝ) (p : Spacetime) :
    Φ i j (p + ![s,t,0,0]) = Φ i j p + ![s,t,0,0] := by
  have he : p + ![s,t,0,0] = retime (p 0+s) (p 1+t) p := by
    ext a
    fin_cases a <;> simp [retime]
  rw [he,retime_Φ]
  ext a
  fin_cases a <;> simp [retime]

theorem retime_jac (h : p ∈ domain i j) (s t : ℝ) :
    jacMat (Φ i j) (retime s t p) = jacMat (Φ i j) p := by
  have he : p + ![s-p 0,t-p 1,0,0] = retime s t p := by
    ext a
    fin_cases a <;> simp [retime]
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ i j) (x := p)
    ![s-p 0,t-p 1,0,0]
  simp only [he,translate_Φ,fderiv_add_const] at hd
  apply Matrix.mulVec_injective
  funext v
  rw [jacobian (retime_domain h _ _),jacobian h,hd]

def long (p : Spacetime) := retime (p 0) 0 p
def short (p : Spacetime) := retime 0 (p 1) p
def corner (p : Spacetime) := retime 0 0 p

theorem long_smooth : ContDiff ℝ ∞ long := by
  apply contDiff_pi.mpr
  intro a
  fin_cases a <;> simp [long,retime] <;> fun_prop

theorem short_smooth : ContDiff ℝ ∞ short := by
  apply contDiff_pi.mpr
  intro a
  fin_cases a <;> simp [short,retime] <;> fun_prop

theorem corner_smooth : ContDiff ℝ ∞ corner := by
  apply contDiff_pi.mpr
  intro a
  fin_cases a <;> simp [corner,retime] <;> fun_prop

theorem long_eq (hp : p 1 = 0) : long p = p := by
  ext a
  fin_cases a <;> simp [long,retime,hp]

theorem short_eq (hp : p 0 = 0) : short p = p := by
  ext a
  fin_cases a <;> simp [short,retime,hp]

/-- Inclusion-exclusion of the two traces. -/
def extend {E : Type*} [AddCommGroup E] (A B : Bool → Spacetime → E) (i : Bool)
    (p : Spacetime) := A i (long p) + B i (short p) - A i (corner p)

theorem extend_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Bool → Spacetime → E} (hA : ContDiff ℝ ∞ (A i)) (hB : ContDiff ℝ ∞ (B i)) :
    ContDiff ℝ ∞ (extend A B i) :=
  ((hA.comp long_smooth).add (hB.comp short_smooth)).sub (hA.comp corner_smooth)

theorem extend_long {E : Type*} [AddCommGroup E] {A B : Bool → Spacetime → E}
    (hAB : A i (corner p) = B i (corner p)) (hp : p 1 = 0) :
    extend A B i p = A i p := by
  rw [extend,long_eq hp,short,hp,hAB]
  exact add_sub_cancel_right _ _

theorem extend_short {E : Type*} [AddCommGroup E] (A B : Bool → Spacetime → E)
    (hp : p 0 = 0) : extend A B i p = B i p := by
  rw [extend,short_eq hp,long,hp]
  exact add_sub_cancel_left _ _

theorem extend_covector {A B : Bool → Spacetime → Spacetime} (h : p ∈ domain i j)
    (hl : A i (long p) = Rechart.pullOne (Φ i j) (A j) (long p))
    (hs : B i (short p) = Rechart.pullOne (Φ i j) (B j) (short p))
    (hc : A i (corner p) = Rechart.pullOne (Φ i j) (A j) (corner p)) :
    extend A B i p = Rechart.pullOne (Φ i j) (extend A B j) p := by
  rw [extend,hl,hs,hc]
  simp only [Rechart.pullOne,long,short,corner,retime_Φ,retime_jac h,extend,Φ_zero,
    Φ_one,Matrix.mulVec_add,Matrix.mulVec_sub]

theorem extend_scalar {E : Type*} [AddCommGroup E] {A B : Bool → Spacetime → E}
    (hl : A i (long p) = A j (Φ i j (long p)))
    (hs : B i (short p) = B j (Φ i j (short p)))
    (hc : A i (corner p) = A j (Φ i j (corner p))) :
    extend A B i p = extend A B j (Φ i j p) := by
  rw [extend,hl,hs,hc]
  simp only [long,short,corner,retime_Φ,extend,Φ_zero,Φ_one]

/-- The fields can be arbitrary smooth extensions away from the indicated
leg. Covariance is required only on the indicated hypersurface. -/
structure LegSources (a : Index) where
  h : Bool → Spacetime → Spacetime
  ψ : Bool → Spacetime → ℝ
  smooth_h : ∀ i, ContDiff ℝ ∞ (h i)
  smooth_ψ : ∀ i, ContDiff ℝ ∞ (ψ i)
  covariant : ∀ i j, ∀ p ∈ domain i j, p a = 0 → h i p = Rechart.pullOne (Φ i j) (h j) p
  invariant : ∀ i j, ∀ p ∈ domain i j, p a = 0 → ψ i p = ψ j (Φ i j p)

def Sources.leg (S : Sources) (a : Index) : LegSources a where
  h := S.h
  ψ := S.ψ
  smooth_h := S.smooth_h
  smooth_ψ := S.smooth_ψ
  covariant i j p h _ := S.covariant i j p h
  invariant i j p h _ := S.invariant i j p h

def Sources.from_legs (L : LegSources 1) (R : LegSources 0) : Sources where
  h := extend L.h R.h
  ψ := extend L.ψ R.ψ
  smooth_h i := extend_smooth (L.smooth_h i) (R.smooth_h i)
  smooth_ψ i := extend_smooth (L.smooth_ψ i) (R.smooth_ψ i)
  covariant i j _ h := extend_covector h
    (L.covariant i j _ (retime_domain h _ _) rfl)
    (R.covariant i j _ (retime_domain h _ _) rfl)
    (L.covariant i j _ (retime_domain h _ _) rfl)
  invariant i j _ h := extend_scalar
    (L.invariant i j _ (retime_domain h _ _) rfl)
    (R.invariant i j _ (retime_domain h _ _) rfl)
    (L.invariant i j _ (retime_domain h _ _) rfl)

def Matched (L : LegSources 1) (R : LegSources 0) : Prop :=
  ∀ i p, p 0 = 0 → p 1 = 0 → L.h i p = R.h i p ∧ L.ψ i p = R.ψ i p

theorem Sources.on_long {L : LegSources 1} {R : LegSources 0}
    (hm : Matched L R) (hp : p 1 = 0) :
    ((from_legs L R).data i).h p = L.h i p ∧ ((from_legs L R).data i).ψ p = L.ψ i p :=
  ⟨extend_long (hm i (corner p) rfl rfl).1 hp, extend_long (hm i (corner p) rfl rfl).2 hp⟩

theorem Sources.on_short (L : LegSources 1) (R : LegSources 0) (hp : p 0 = 0) :
    ((from_legs L R).data i).h p = R.h i p ∧ ((from_legs L R).data i).ψ p = R.ψ i p :=
  ⟨extend_short _ _ hp, extend_short _ _ hp⟩

end NullPenrose.Characteristic.Goursat.Chart.Stereo
