import ResidualImplicationSyndrome
import TwoCNFAffineHull
import ResidualAffineBinaryCoverCNF

namespace CanonicalResidual.ImplicationSyndrome.Binary

open Cslib.Logic.PL
open Cslib.BitString (bitEquiv)
open ParityMajorityCover (BitField Vector Word)
open CanonicalResidual.AffineBinaryCover (readBits)

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def flipped (base : Word ι) (v : ι) : Literal ι := (v,!base v)

def rules (f : CNF ι) (base : Word ι) : Implications ι where
  path u v := Relation.ReflTransGen f.Implies (flipped base u) (flipped base v)
  refl _ := .refl
  trans := Relation.ReflTransGen.trans

def changeOn (base : Word ι) (M : Finset ι) : Word ι :=
  fun v => if v ∈ M then !base v else base v

omit [Fintype ι] in
theorem change_inside {base : Word ι} {M : Finset ι} {v : ι} (hit : v ∈ M) :
    changeOn base M v = !base v := ite_eq_left hit

omit [Fintype ι] in
theorem change_outside {base : Word ι} {M : Finset ι} {v : ι} (off : v ∉ M) :
    changeOn base M v = base v := ite_eq_right off

omit [Fintype ι] in
private theorem changed_iff (base : Word ι) (M : Finset ι) (v : ι) :
    changeOn base M v = !base v ↔ v ∈ M := by
  by_cases hit : v ∈ M
  · simp [hit,changeOn]
  · simp [hit,changeOn]

theorem model_closed {f : CNF ι} {base : Word ι} {M : Finset ι}
    (sat : f.eval (changeOn base M) = true) : Closed (rules f base) M := by
  intro u hu v linked
  exact (changed_iff base M v).mp (CNF.eval_of_reach sat linked (change_inside hu))

omit [Fintype ι] [DecidableEq ι] in
private theorem step {f : CNF ι} {r : Clause ι} {u v : Literal ι}
    (seen : r ∈ f) (hu : u ∈ r) (hv : v ∈ r) (only : ∀ w ∈ r, w = u ∨ w = v) :
    f.Implies u.negate v := by
  refine ⟨r,seen,?_,hv,?_⟩
  · simpa using hu
  · simpa using only

omit [Fintype ι] in
private theorem changed_within {M N : Finset ι} (sub : N ⊆ M) (base : Word ι)
    (v : ι) (bit : Bool) (fromBase : base v = bit) (fromModel : changeOn base M v = bit) :
    changeOn base N v = bit := by
  by_cases h : v ∈ N
  · exact (change_inside h).trans ((change_inside (sub h)).symm.trans fromModel)
  · exact (change_outside h).trans fromBase

private theorem binary_conflict {f : CNF ι} {base : Word ι} {M N : Finset ι}
    (sub : N ⊆ M) (closed : Closed (rules f base) N) {u v : Literal ι} (edge : f.Implies u.negate v)
    (left : base u.1 = u.2) (right : changeOn base M v.1 = v.2)
    (badLeft : changeOn base N u.1 ≠ u.2) (badRight : changeOn base N v.1 ≠ v.2) : False := by
  have first : u.1 ∈ N := by
    by_contra outside
    exact badLeft ((change_outside outside).trans left)
  have lastOff : v.1 ∉ N := fun h =>
    badRight ((change_inside h).trans ((change_inside (sub h)).symm.trans right))
  have lastOn : v.1 ∈ M := by
    by_contra outside
    exact badRight ((change_outside lastOff).trans ((change_outside outside).symm.trans right))
  have x : flipped base u.1 = u.negate := by
    rcases u with ⟨p,b⟩
    simp [flipped,Std.Sat.Literal.negate,left]
  have y : flipped base v.1 = v := Prod.ext rfl ((change_inside lastOn).symm.trans right)
  have connection : (rules f base).path u.1 v.1 := by
    change Relation.ReflTransGen f.Implies (flipped base u.1) (flipped base v.1)
    rw [x,y]
    exact .single edge
  exact lastOff (closed _ first _ connection)

theorem model_down {f : CNF ι} {base : Word ι} {M N : Finset ι}
    (width : ∀ r ∈ f, r.length ≤ 2) (anchor : f.eval base = true)
    (live : f.eval (changeOn base M) = true) (sub : N ⊆ M) (closed : Closed (rules f base) N) :
    f.eval (changeOn base N) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have hb := (CNF.eval_eq_true_iff ..).mp anchor r hr
  have hm := (CNF.eval_eq_true_iff ..).mp live r hr
  rcases r with _ | ⟨u,_ | ⟨v,tail⟩⟩
  · simp at hb
  · have read (a : Word ι) : Clause.eval a [u] = true ↔ a u.1 = u.2 := by
      simp [Clause.eval_cons,Literal.eval]
    exact (read _).mpr (changed_within sub base _ _ ((read _).mp hb) ((read _).mp hm))
  · have empty : tail = [] := by
      have fit := width _ hr
      cases tail with
      | nil => rfl
      | cons c tail => simp at fit
    subst tail
    have read (a : Word ι) : Clause.eval a [u,v] = true ↔ a u.1 = u.2 ∨ a v.1 = v.2 := by
      simp [Clause.eval_cons,Literal.eval,Bool.or_eq_true]
    apply (read _).mpr
    by_contra! reject
    rcases (read base).mp hb with left | right <;> rcases (read (changeOn base M)).mp hm with mleft | mright
    · exact reject.1 (changed_within sub base _ _ left mleft)
    · exact binary_conflict sub closed (step hr (by simp) (by simp) (by simp))
        left mright reject.1 reject.2
    · have edge : f.Implies v.negate u := step hr (by simp) (by simp) (by
        intro w hw
        exact ((by simpa using hw : w = u ∨ w = v)).symm)
      exact binary_conflict sub closed edge right mleft reject.2 reject.1
    · exact reject.2 (changed_within sub base _ _ right mright)

omit [Fintype ι] in
theorem bits_change (base : Word ι) (M : Finset ι) :
    readBits (changeOn base M) = readBits base + indicator M := by
  funext v
  change bitEquiv.symm (changeOn base M v) = bitEquiv.symm (base v) + indicator M v
  by_cases hit : v ∈ M
  · rw [change_inside hit,indicator,ite_eq_left hit]
    cases base v <;> decide
  · rw [change_outside hit,indicator,ite_eq_right hit,add_zero]

theorem binary_signature_exact {f : CNF ι} (width : ∀ r ∈ f, r.length ≤ 2)
    {base : Word ι} (anchor : f.eval base = true) {k : Nat}
    (observe : Vector ι →ₗ[BitField] Vector (Fin k)) (target : Vector (Fin k)) :
    (∃ a : Word ι, f.eval a = true ∧ observe (readBits a) = target) ↔
      ∃ seeds : Finset ι, seeds.card ≤ k ∧
        f.eval (changeOn base (closure (rules f base) seeds)) = true ∧
        observe (readBits (changeOn base (closure (rules f base) seeds))) = target := by
  classical
  constructor
  · rintro ⟨a,sat,observed⟩
    let M : Finset ι := Finset.univ.filter (fun v => a v ≠ base v)
    have same : changeOn base M = a := by
      funext v
      by_cases eq : a v = base v
      · exact (change_outside (by simp [M,eq])).trans eq.symm
      · rw [change_inside (show v ∈ M by simp [M,eq])]
        cases av : a v <;> cases bv : base v <;> simp_all
    have live : f.eval (changeOn base M) = true := same.symm ▸ sat
    obtain ⟨s,_,short,_,yes,value⟩ := few_generators observe
      (fun N => f.eval (changeOn base N) = true)
      (fun sub closed model => model_down width anchor model sub closed) (model_closed live) live
    refine ⟨s,short,yes,?_⟩
    rw [bits_change,map_add,value,← map_add,← bits_change,same]
    exact observed
  · rintro ⟨s,_,valid,value⟩
    exact ⟨changeOn base (closure (rules f base) s),valid,value⟩

end CanonicalResidual.ImplicationSyndrome.Binary
