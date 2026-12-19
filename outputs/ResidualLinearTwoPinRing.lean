import ResidualLinearSevenNoUnit
import ResidualSemanticSupportBinaryQuotientNative

/-! A directed binary implication ring uses one Boolean value, even when
wide rows still couple its different vertices. -/
namespace CanonicalResidual.LinearTwoPinMinimum.Ring

open Cslib.Logic.PL Finset DistinctSupports

def successor (n i : Nat) : Nat := if i+1 = n then 0 else i+1

def edge (n i : Nat) : Clause Nat := [(i+2,false),(successor n i+2,true)]

def ring (n : Nat) : CNF Nat := (List.range n).map (edge n)

def Local (n : Nat) (tail : CNF Nat) : Prop := ∀ v ∈ tail.vars, ∃ i < n, v = i+2

private theorem step_model {n : Nat} {a : Nat → Bool} (model : (ring n).eval a = true)
    {i : Nat} (live : i < n) (holds : a (i+2) = true) : a (successor n i+2) = true := by
  have present : edge n i ∈ ring n := List.mem_map_of_mem (List.mem_range.mpr live)
  have each := (CNF.eval_eq_true_iff ..).mp model _ present
  simpa [edge,Clause.eval_cons,Literal.eval,holds] using each

theorem ring_uniform {n : Nat} {a : Nat → Bool} (model : (ring n).eval a = true) {i : Nat} (live : i < n) :
    a (i+2) = a 2 := by
  have fromZero (j : Nat) (used : j < n) (zero : a 2 = true) : a (j+2) = true := by
    induction j with
    | zero => exact zero
    | succ j ih =>
      have inside : j < n := by omega
      have interior : j+1 ≠ n := by omega
      simpa [successor,interior] using (step_model model inside (ih inside))
  have toZero (k j : Nat) (endAt : j+k+1 = n) (on : a (j+2) = true) : a 2 = true := by
    induction k generalizing j with
    | zero =>
      have last : j+1 = n := by omega
      have inside : j < n := by omega
      simpa [successor,last] using (step_model model inside on)
    | succ k ih =>
      have more : j+1+k+1 = n := by omega
      have interior : j+1 ≠ n := by omega
      have inside : j < n := by omega
      exact ih (j+1) more (by simpa [successor,interior] using step_model model inside on)
  apply Bool.eq_iff_iff.mpr
  exact ⟨toZero (n-1-i) i (by omega),fromZero i live⟩

theorem ring_constant (n : Nat) (b : Bool) : (ring n).eval (fun _ => b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  cases b <;> rfl

theorem ring_join_sat {n : Nat} {tail : CNF Nat} (localNames : Local n tail) :
    (ring n ++ tail : CNF Nat).Satisfiable ↔ ∃ b : Bool, tail.eval (fun _ => b) = true := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨base,yes⟩ := Bool.and_eq_true_iff.mp (by rwa [CNF.eval_append] at model)
    have agree : ∀ v ∈ tail.vars,a v = a 2 := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := localNames v hv
      exact ring_uniform base hi
    exact ⟨a 2,(CNF.eval_congr agree).symm.trans yes⟩
  · rintro ⟨b,yes⟩
    exact ⟨fun _ => b,by rw [CNF.eval_append,ring_constant,yes]; rfl⟩

theorem ring_names (n : Nat) (v : Nat) : v ∈ (ring n).vars ↔ ∃ i < n,v = i+2 := by
  constructor
  · intro used
    obtain ⟨r,inRing,b,lit⟩ := CNF.mem_vars.mp used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inRing
    have bound := List.mem_range.mp hi
    rcases List.mem_cons.mp lit with same | next
    · exact ⟨i,bound,congrArg Prod.fst same⟩
    · have equal := congrArg Prod.fst (List.mem_singleton.mp next)
      refine ⟨successor n i,?_,equal⟩
      unfold successor
      split <;> omega
  · rintro ⟨i,hi,rfl⟩
    exact CNF.mem_vars.mpr ⟨edge n i,List.mem_map_of_mem (List.mem_range.mpr hi),false,List.mem_cons_self⟩

open CanonicalResidual.SemanticSupport

private theorem in_small {n : Nat} {tail : CNF Nat} {v : Nat} (inside : v ∈ (ring n).vars) :
    v ∈ (SignedSaturation.smallRows (ring n ++ tail)).vars := by
  obtain ⟨r,old,b,used⟩ := CNF.mem_vars.mp inside
  have two : r.length ≤ 2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp old
    exact le_rfl
  have small : r ∈ SignedSaturation.smallRows (ring n ++ tail) := by
    unfold SignedSaturation.smallRows
    exact List.mem_filter.mpr ⟨List.mem_append_left _ old,decide_eq_true two⟩
  exact CNF.mem_vars.mpr ⟨r,small,b,used⟩

theorem ring_shared_rep {n : Nat} {tail : CNF Nat} {u v : Nat}
    (hu : u ∈ (ring n).vars) (hv : v ∈ (ring n).vars) :
    let f : CNF Nat := ring n ++ tail
    HornPair.representative f (SemanticSupport.BinaryQuotient.edges f) u =
      HornPair.representative f (SemanticSupport.BinaryQuotient.edges f) v := by
  let f : CNF Nat := ring n ++ tail
  have related : ∀ a, (SignedSaturation.smallRows f).eval a = true →
      a u = SignedPropagationSubstitution.signedValue (a v) false := by
    intro a accepted
    have model : (ring n).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => by
      have size : r.length ≤ 2 := by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; simp [edge]
      apply (CNF.eval_eq_true_iff ..).mp accepted r
      unfold SignedSaturation.smallRows f
      exact List.mem_filter.mpr ⟨List.mem_append_left _ hr,decide_eq_true size⟩
    obtain ⟨i,hi,rfl⟩ := (ring_names n u).mp hu
    obtain ⟨j,hj,rfl⟩ := (ring_names n v).mp hv
    have same := (ring_uniform model hi).trans (ring_uniform model hj).symm
    simpa [SignedPropagationSubstitution.signedValue] using same
  exact SemanticSupport.BinaryQuotient.shared_representative (in_small (tail := tail) hu) (in_small (tail := tail) hv) related

theorem ring_quotient_binary {n : Nat} {tail : CNF Nat} (nonempty : 0 < n) (localNames : Local n tail) :
    ∀ r ∈ BinaryQuotient.prepare (ring n ++ tail), r.length ≤ 2 := by
  let f : CNF Nat := ring n ++ tail
  let es := BinaryQuotient.edges f
  let representative := HornPair.representative f es 2
  have first : 2 ∈ (ring n).vars := (ring_names n 2).mpr ⟨0,nonempty,rfl⟩
  intro r used
  change r ∈ (HornPair.clean (HornPair.quotientWith f es)).dedup at used
  obtain ⟨before,kept,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  change before ∈ SignedPropagationSubstitution.rewrite (HornPair.assignmentAt f es) f at kept
  obtain ⟨raw,inF,rfl⟩ := List.mem_map.mp (List.mem_filter.mp kept).1
  let renamed := raw.map (SignedPropagationSubstitution.rename (HornPair.assignmentAt f es))
  have subset : renamed.dedup.toFinset ⊆ ({(representative,false),(representative,true)} : Finset (Literal Nat)) := by
    rintro ⟨v,b⟩ member
    obtain ⟨lit,old,mapped⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp member))
    have original : lit.1 ∈ (ring n).vars := by
      rcases List.mem_append.mp inF with base | extra
      · exact CNF.mem_vars.mpr ⟨raw,base,lit.2,old⟩
      · exact (ring_names n lit.1).mpr (localNames _ (CNF.mem_vars.mpr ⟨raw,extra,lit.2,old⟩))
    have equal : v = representative :=
      (congrArg Prod.fst mapped).symm.trans (ring_shared_rep (tail := tail) original first)
    cases b <;> simp [equal]
  have count := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at count
  have bound : ({(representative,false),(representative,true)} : Finset (Literal Nat)).card ≤ 2 := by
    simp
  exact count.trans bound

end CanonicalResidual.LinearTwoPinMinimum.Ring
