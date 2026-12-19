import ResidualTwoPinChoiceStructuralNative

/-! Collapse an activated copy's private head/tail chains into their
source clauses. A checked packet list records the simultaneous projection. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (sameClauses sameClauses_eval)

set_option maxRecDepth 8500
set_option maxHeartbeats 2400000

abbrev Packet := Pair × (Literal Nat × (Literal Nat × Literal Nat))

def clause (k : Packet) : Clause Nat := [k.2.1,k.2.2.1,k.2.2.2]

def sourceRows (ks : List Packet) : CNF Nat := ks.map clause

def heads (ks : List Packet) : List Nat := ks.map fun k => k.1.1

def tails (ks : List Packet) : List Nat := ks.map fun k => k.1.2

def top (p ht : Pair) : Clause Nat := [(p.1,false),(p.2,false),(ht.1,true)]

def middle (k : Packet) : Clause Nat := [(k.1.1,false),k.2.1,(k.1.2,true)]

def bottom (k : Packet) : Clause Nat := [(k.1.2,false),k.2.2.1,k.2.2.2]

def gadgetRows (p : Pair) (k : Packet) : CNF Nat := [top p k.1,middle k,bottom k]

def rebuild (p : Pair) (ks : List Packet) : CNF Nat :=
  [(p.1,true)] :: [(p.2,true)] :: ks.flatMap (gadgetRows p)

def fixedTrue (p : Pair) (ks : List Packet) : List Nat := pairNames p ++ heads ks

def fresh (p : Pair) (ks : List Packet) : Bool :=
  decide (heads ks).Nodup && (decide (tails ks).Nodup &&
    (separated (pairNames p) (heads ks) &&
      (separated (fixedTrue p ks) (tails ks) &&
        separated (fixedTrue p ks ++ tails ks) (sourceRows ks).vars)))

theorem fresh_exact (p : Pair) (ks : List Packet) :
    fresh p ks = true ↔ (heads ks).Nodup ∧ (tails ks).Nodup ∧
      (∀ v ∈ pairNames p,v ∉ heads ks) ∧ (∀ v ∈ fixedTrue p ks,v ∉ tails ks) ∧
        ∀ v ∈ fixedTrue p ks ++ tails ks,v ∉ (sourceRows ks).vars := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,separated_exact]

def lift (p : Pair) (ks : List Packet) (a : Assignment) : Assignment := fun n =>
  if (fixedTrue p ks).contains n then true
  else match ks.find? (fun k => k.1.2 == n) with
    | some k => !k.2.1.eval a
    | none => a n

theorem unique_packet {ks : List Packet} (key : Packet → Nat) (distinct : (ks.map key).Nodup)
    {p q : Packet} (hp : p ∈ ks) (hq : q ∈ ks) (same : key p = key q) : p = q := by
  obtain ⟨i,ui,rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j,uj,rfl⟩ := List.mem_iff_getElem.mp hq
  have pi : i < (ks.map key).length := by simpa using ui
  have pj : j < (ks.map key).length := by simpa using uj
  have equal : (ks.map key)[i] = (ks.map key)[j] := by simpa only [List.getElem_map] using same
  have ij := distinct.eq_of_getElem_eq pi pj equal
  subst j
  rfl

private theorem find_tail {ks : List Packet} (distinct : (tails ks).Nodup)
    {k : Packet} (used : k ∈ ks) : ks.find? (fun r => r.1.2 == k.1.2) = some k := by
  cases hit : ks.find? (fun r => r.1.2 == k.1.2) with
  | none =>
      exact ((List.find?_eq_none.mp hit) k used (beq_self_eq_true _)).elim
  | some q =>
      have on := List.mem_of_find?_eq_some hit
      have checked := List.find?_some (p := fun r : Packet => r.1.2 == k.1.2) hit
      have eq : q.1.2 = k.1.2 := beq_iff_eq.mp checked
      rw [unique_packet (fun k => k.1.2) distinct on used eq]

private theorem rebuild_eval (p : Pair) (ks : List Packet) (a : Assignment) :
    (rebuild p ks).eval a = true ↔ enabled a p ∧ ∀ k ∈ ks,(gadgetRows p k).eval a = true := by
  simp only [rebuild,enabled,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    Bool.or_false,beq_iff_eq,Bool.and_eq_true,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all k hk
    exact (CNF.eval_eq_true_iff ..).mpr (fun c used => all c (List.mem_flatMap.mpr ⟨k,hk,used⟩))
  · intro all c hc
    obtain ⟨k,hk,used⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (all k hk) c used

private theorem gate_eval (a : Assignment) (p : Pair) (k : Packet) (on : enabled a p) :
    (gadgetRows p k).eval a = true ↔
      a k.1.1 = true ∧ (k.2.1.eval a || a k.1.2) = true ∧
        (!a k.1.2 || (k.2.2.1.eval a || k.2.2.2.eval a)) = true := by
  cases bit : a k.1.1 <;> simp [gadgetRows,top,middle,bottom,CNF.eval_cons,Clause.eval_cons,
    Literal.eval,on.1,on.2,bit,Bool.and_eq_true]

theorem rebuilt_implies_source {p : Pair} {ks : List Packet} {a : Assignment}
    (fit : (rebuild p ks).eval a = true) : (sourceRows ks).eval a = true := by
  obtain ⟨on,each⟩ := (rebuild_eval ..).mp fit
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨k,inJobs,rfl⟩ := List.mem_map.mp used
  obtain ⟨_,mid,tail⟩ := (gate_eval a p k on).mp (each k inJobs)
  cases bit : a k.1.2
  · simp only [bit,Bool.or_false] at mid
    simp [clause,Clause.eval_cons,mid]
  · simp only [bit,Bool.not_true,Bool.false_or] at tail
    simp [clause,Clause.eval_cons,tail]

theorem lift_source_agrees {p : Pair} {ks : List Packet} (ok : fresh p ks = true)
    (a : Assignment) {n : Nat} (source : n ∈ (sourceRows ks).vars) : lift p ks a n = a n := by
  have away := ((fresh_exact ..).mp ok).2.2.2.2
  have notFixed : (fixedTrue p ks).contains n = false := Bool.eq_false_iff.mpr
    (fun h => away n (List.mem_append_left _ (List.contains_iff_mem.mp h)) source)
  have notTail : ks.find? (fun r => r.1.2 == n) = none := by
    apply List.find?_eq_none.mpr
    intro k used found
    have here : n ∈ tails ks := List.mem_map.mpr ⟨k,used,beq_iff_eq.mp found⟩
    exact away n (List.mem_append_right _ here) source
  simp only [lift,notFixed,Bool.false_eq_true,ite_false,notTail]

theorem lift_source_model {p : Pair} {ks : List Packet} (ok : fresh p ks = true)
    {a : Assignment} (fit : (sourceRows ks).eval a = true) :
    (rebuild p ks).eval (lift p ks a) = true := by
  let m := lift p ks a
  have fixed (n : Nat) (used : n ∈ fixedTrue p ks) : m n = true := by
    simp only [m,lift,List.contains_iff_mem.mpr used,ite_true]
  have on : enabled m p :=
    ⟨fixed _ (List.mem_append_left _ List.mem_cons_self),fixed _ (List.mem_append_left _ (by simp [pairNames]))⟩
  apply (rebuild_eval ..).mpr
  refine ⟨on,fun k used => ?_⟩
  apply (gate_eval m p k on).mpr
  have data := (fresh_exact ..).mp ok
  have tailIn : k.1.2 ∈ tails ks := List.mem_map.mpr ⟨k,used,rfl⟩
  have tailFree : (fixedTrue p ks).contains k.1.2 = false := Bool.eq_false_iff.mpr
    (fun h => data.2.2.2.1 _ (List.contains_iff_mem.mp h) tailIn)
  have tailBit : m k.1.2 = !k.2.1.eval a := by
    simp only [m,lift,tailFree,Bool.false_eq_true,ite_false,find_tail data.2.1 used]
  have agree (l : Literal Nat) (member : l ∈ clause k) : l.eval m = l.eval a := by
    change (m l.1 == l.2) = (a l.1 == l.2)
    have var : l.1 ∈ (sourceRows ks).vars := CNF.mem_vars.mpr
      ⟨clause k,List.mem_map.mpr ⟨k,used,rfl⟩,l.2,member⟩
    have matchBit : m l.1 = a l.1 := lift_source_agrees ok a var
    rw [matchBit]
  have headBit : m k.1.1 = true := fixed _ (List.mem_append_right _ (List.mem_map.mpr ⟨k,used,rfl⟩))
  have c1 := agree k.2.1 List.mem_cons_self
  have c2 := agree k.2.2.1 (by simp [clause])
  have c3 := agree k.2.2.2 (by simp [clause])
  have row := (CNF.eval_eq_true_iff ..).mp fit (clause k) (List.mem_map.mpr ⟨k,used,rfl⟩)
  refine ⟨headBit,?_,?_⟩
  · rw [c1,tailBit]
    cases k.2.1.eval a <;> rfl
  · rw [tailBit,c2,c3,Bool.not_not]
    simpa only [clause,Clause.eval_cons,Clause.eval_nil,Bool.or_false] using row

theorem rebuild_sat {p : Pair} {ks : List Packet} (ok : fresh p ks = true) :
    (rebuild p ks).Satisfiable ↔ (sourceRows ks).Satisfiable := by
  constructor
  · rintro ⟨a,fit⟩
    exact ⟨a,rebuilt_implies_source fit⟩
  · rintro ⟨a,fit⟩
    exact ⟨lift p ks a,lift_source_model ok fit⟩

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains
