import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxChain

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 21500
set_option maxHeartbeats 10000000

abbrev Phase := Bool × Bool × Bool × Bool
abbrev Names := List Nat
abbrev Input := Names × Names × List Phase
abbrev Result := Names × CNF Nat

def phaseBank : List Phase :=
  FourBoundary.phases.flatMap (fun b => [(false,b),(true,b)])

theorem mem_phaseBank (p : Phase) : p ∈ phaseBank := by
  obtain ⟨b,p⟩ := p
  cases b <;> exact List.mem_flatMap.mpr ⟨p,FourBoundary.mem_phases p,by simp⟩

def missing (table : List Phase) : List Phase := phaseBank.filter (fun p => !table.contains p)

theorem mem_missing {table : List Phase} {p : Phase} : p ∈ missing table ↔ p ∉ table := by
  simp [missing,mem_phaseBank]

def pin (ports : Names) (i : Nat) : Nat := ports[i]?.getD 0

def phase (ports : Names) (a : Nat → Bool) : Phase :=
  let first := a (pin ports 0)
  (a (pin ports 1) ^^ first,a (pin ports 2) ^^ first,a (pin ports 3) ^^ first,a (pin ports 4) ^^ first)

def signedRow (ports : Names) (hole : Phase) : Clause Nat :=
  [(pin ports 0,false),(pin ports 1,hole.1),(pin ports 2,hole.2.1),
    (pin ports 3,hole.2.2.1),(pin ports 4,hole.2.2.2)]

theorem signedRow_exact (ports : Names) (hole : Phase) (a : Nat → Bool) :
    rowMix a (signedRow ports hole) ↔ phase ports a ≠ hole := by
  obtain ⟨i,j,k,l⟩ := hole
  cases i <;> cases j <;> cases k <;> cases l <;>
    cases h0 : a (pin ports 0) <;> cases h1 : a (pin ports 1) <;>
    cases h2 : a (pin ports 2) <;> cases h3 : a (pin ports 3) <;> cases h4 : a (pin ports 4) <;>
    simp [rowMix,signedRow,phase,Clause.eval_cons,Literal.eval,h0,h1,h2,h3,h4]

theorem signedRow_support {ports : Names} (five : ports.length = 5) (hole : Phase) :
    (signedRow ports hole).map Prod.fst ⊆ ports := by
  have label (i : Nat) (atPin : i < 5) : pin ports i ∈ ports := by
    have bound : i < ports.length := by simpa [five] using atPin
    simpa only [pin,List.getElem?_eq_getElem bound,Option.getD_some] using
      (List.getElem_mem (l := ports) (n := i) bound)
  simp [signedRow,List.cons_subset,label]

def emit (ports : Names) (u v : Nat) (hole : Phase) : CNF Nat :=
  [[(pin ports 0,false),(pin ports 1,hole.1),(u,true)],
   [(u,false),(pin ports 2,hole.2.1),(v,true)],
   [(v,false),(pin ports 3,hole.2.2.1),(pin ports 4,hole.2.2.2)]]

theorem emit_chain (ports : Names) (u v : Nat) (hole : Phase) :
    emit ports u v hole = chain (signedRow ports hole) [u,v] := rfl

theorem emit_exact {ports : Names} (five : ports.length = 5) {u v : Nat}
    (different : u ≠ v) (offU : u ∉ ports) (offV : v ∉ ports) (hole : Phase) (a : Nat → Bool) :
    phase ports a ≠ hole ↔
      ∃ b : Nat → Bool, (∀ x ∉ [u,v], b x = a x) ∧ (emit ports u v hole).evalNAE b = true := by
  have off : ∀ x ∈ [u,v], x ∉ (signedRow ports hole).map Prod.fst := by
    intro x listed
    simp at listed
    rcases listed with rfl | rfl
    · exact fun used => offU (signedRow_support five hole used)
    · exact fun used => offV (signedRow_support five hole used)
  rw [← signedRow_exact,emit_chain]
  exact chain_projection (signedRow ports hole) [u,v] (by rfl) (by simp [different]) off a

def available (ports palette : Names) : Names :=
  ((palette.filter (fun x => !ports.contains x)).dedup).take 2

theorem available_data (ports palette : Names) :
    (available ports palette).Nodup ∧
      ∀ x ∈ available ports palette, x ∈ palette ∧ x ∉ ports := by
  constructor
  · exact ((List.take_sublist ..).nodup (List.nodup_dedup _))
  · intro x seen
    have filt := List.mem_dedup.mp ((List.take_sublist ..).subset seen)
    simpa using List.mem_filter.mp filt

def pinCheck (ports : Names) : Bool := (ports.length == 5) && (ports.dedup == ports)

def compile (q : Input) : Option Result :=
  if pinCheck q.1 then
    match available q.1 q.2.1, missing q.2.2 with
    | [u,v],[hole] => some ([u,v],emit q.1 u v hole)
    | _,_ => none
  else none

theorem compile_data {q : Input} {r : Result} (found : compile q = some r) :
    q.1.length = 5 ∧ q.1.Nodup ∧ ∃ (u v : Nat) (hole : Phase),
      available q.1 q.2.1 = [u,v] ∧ missing q.2.2 = [hole] ∧ r = ([u,v],emit q.1 u v hole) := by
  cases checked : pinCheck q.1
  · simp [compile,checked] at found
  · have props : q.1.length = 5 ∧ q.1.dedup = q.1 := by simpa [pinCheck] using checked
    refine ⟨props.1,props.2 ▸ List.nodup_dedup _,?_⟩
    cases haveNames : available q.1 q.2.1 with
    | nil => simp [compile,checked,haveNames] at found
    | cons u rest =>
      cases rest with
      | nil => simp [compile,checked,haveNames] at found
      | cons v rest =>
        cases rest with
        | cons w rest => simp [compile,checked,haveNames] at found
        | nil =>
          cases rejects : missing q.2.2 with
          | nil => simp [compile,checked,haveNames,rejects] at found
          | cons hole rest =>
            cases rest with
            | cons second rest => simp [compile,checked,haveNames,rejects] at found
            | nil => exact ⟨u,v,hole,rfl,rfl,by simpa [compile,checked,haveNames,rejects] using found.symm⟩

theorem compile_complete {q : Input} (five : q.1.length = 5) (distinct : q.1.Nodup)
    {hole : Phase} (one : missing q.2.2 = [hole]) (two : (available q.1 q.2.1).length = 2) :
    ∃ result, compile q = some result := by
  have checked : pinCheck q.1 = true := by simp [pinCheck,five,List.dedup_eq_self.mpr distinct]
  obtain ⟨u,v,picked⟩ := List.length_eq_two.mp two
  exact ⟨([u,v],emit q.1 u v hole),by simp [compile,checked,picked,one]⟩

theorem compile_exact {q : Input} {r : Result} (found : compile q = some r) (a : Nat → Bool) :
    phase q.1 a ∈ q.2.2 ↔
      ∃ b : Nat → Bool, (∀ x ∉ r.1, b x = a x) ∧ r.2.evalNAE b = true := by
  obtain ⟨five,_,u,v,hole,picked,rejected,rfl⟩ := compile_data found
  obtain ⟨unique,within⟩ := available_data q.1 q.2.1
  rw [picked] at unique within
  have different : u ≠ v := by simpa using unique
  have offU := (within u (by simp)).2
  have offV := (within v (by simp)).2
  have accept : phase q.1 a ∈ q.2.2 ↔ phase q.1 a ≠ hole := by
    have facts := (mem_missing (table := q.2.2) (p := phase q.1 a)).not
    simpa [rejected] using facts.symm
  exact accept.trans (emit_exact five different offU offV hole a)

theorem compile_resources {q : Input} {r : Result} (found : compile q = some r) :
    r.1.length = 2 ∧ r.1.Nodup ∧ (∀ x ∈ r.1, x ∈ q.2.1 ∧ x ∉ q.1) ∧
      r.2.length = 3 ∧ ∀ row ∈ r.2, row.length = 3 := by
  obtain ⟨_,_,u,v,hole,picks,_,rfl⟩ := compile_data found
  obtain ⟨unique,used⟩ := available_data q.1 q.2.1
  rw [picks] at unique used
  have sizes := chain_size (signedRow q.1 hole) [u,v] (by rfl)
  exact ⟨rfl,unique,used,by rw [emit_chain]; exact sizes.1,by rw [emit_chain]; exact sizes.2⟩

#print axioms emit_exact
#print axioms compile_complete
#print axioms compile_exact
#print axioms compile_resources

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
