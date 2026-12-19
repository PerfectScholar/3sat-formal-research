import ResidualChoiceFrontierMajorityTiesNative
import ResidualChoiceFrontierClauseSelector

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ties

open Cslib.Logic.PL

def cyclicLink : Table :=
  ([0,1],[[none,some false],[some false,some true],[some true,none]])

private def shiftedTies (v : Nat) : Value := if v = 0 then none else some false

theorem cyclicLink_no_uniform_tie (k : Value) :
    ¬ TableClosedBy (rule (fun _ => k)) cyclicLink := by
  rw [table_closed_iff (t := cyclicLink) (u := 0) (v := 1) rfl (by decide)]
  rcases k with _ | (_ | _) <;> decide +kernel

theorem cyclicLink_accepted : decideSymmetric [cyclicLink] = some true := by
  have compatible : TableClosedBy (rule shiftedTies) cyclicLink := by
    rw [table_closed_iff (t := cyclicLink) (u := 0) (v := 1) rfl (by decide)]
    decide +kernel
  have known : Sat [cyclicLink] := ⟨shiftedTies,by
    intro t ht
    rw [List.mem_singleton.mp ht]
    decide +kernel⟩
  obtain ⟨b,found⟩ := (decideSymmetric_total (ts := [cyclicLink])).mpr
    ⟨fun t ht => (List.mem_singleton.mp ht).symm ▸ (Nat.le_refl 2),
      shiftedTies,fun t ht => (List.mem_singleton.mp ht).symm ▸ compatible⟩
  have yes := (decideSymmetric_exact found).mpr known
  rwa [yes] at found

private theorem edge_blocks_majority (op : Operations) (i : Nat) (l : ClauseSelector.Lit)
    (key : Value) (onRainbow : op.apply (ClauseSelector.selectorName i) none
      (some false) (some true) = key) :
    ¬ TableClosedBy op (ClauseSelector.edge i (l,key)) := by
  intro closed
  let selector := ClauseSelector.selectorName i
  let wire := ClauseSelector.truthName l.1
  have separate : wire ≠ selector := by
    change 2*l.1 ≠ 2*i+1
    omega
  let assign (x : Value) (v : Nat) : Value :=
    if v = selector then x else some (if x = key then l.2 else !l.2)
  have readsSel (x : Value) : assign x selector = x := by simp [assign]
  have readsWire (x : Value) : assign x wire = some (if x = key then l.2 else !l.2) := by
    simp [assign,separate]
  have good (x : Value) : eval (ClauseSelector.edge i (l,key)) (assign x) = true := by
    apply (ClauseSelector.edge_exact i (l,key) (assign x)).mpr
    change assign x selector = key → ClauseSelector.truth (assign x wire) = l.2
    simp [readsSel,readsWire,ClauseSelector.truth]
  let result := combineBy op (assign none) (assign (some false)) (assign (some true))
  have valid : eval (ClauseSelector.edge i (l,key)) result = true :=
    closed _ _ _ (good _) (good _) (good _)
  have picked : result selector = key := by simpa [result,combineBy,readsSel] using onRainbow
  have reject : ClauseSelector.truth (result wire) = !l.2 := by
    change ClauseSelector.truth (op.apply wire (assign none wire)
      (assign (some false) wire) (assign (some true) wire)) = !l.2
    simp only [readsWire]
    rcases key with _ | (_ | _) <;> simp [ClauseSelector.truth,op.left,op.middle,op.right]
  have forced := (ClauseSelector.edge_exact i (l,key) result).mp valid picked
  change ClauseSelector.truth (result wire) = l.2 at forced
  rw [reject] at forced
  cases l with
  | mk v sign => cases sign <;> contradiction

private theorem tagged_covers {c : Clause Nat} (len : 3 ≤ c.length) (k : Value) :
    ∃ l,(l,k) ∈ ClauseSelector.tagged c := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,tail⟩⟩⟩ <;> simp at len
  rcases k with _ | (_ | _)
  · exact ⟨a,by simp [ClauseSelector.tagged,palette]⟩
  · exact ⟨b,by simp [ClauseSelector.tagged,palette]⟩
  · exact ⟨d,by simp [ClauseSelector.tagged,palette]⟩

theorem compiled_large_no_majority {f : CNF Nat} {c : Clause Nat}
    (source : c ∈ f) (width : 3 ≤ c.length) :
    ¬ ∃ op : Operations,∀ t ∈ ClauseSelector.compile f,TableClosedBy op t := by
  rintro ⟨op,closed⟩
  obtain ⟨i,hi,entry⟩ := List.mem_iff_getElem.mp source
  have clause : (c,i) ∈ f.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,entry⟩)
  let key := op.apply (ClauseSelector.selectorName i) none (some false) (some true)
  obtain ⟨l,hl⟩ := tagged_covers width key
  have edge : ClauseSelector.edge i (l,key) ∈ ClauseSelector.compile f :=
    List.mem_flatMap.mpr ⟨(c,i),clause,
      List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩
  exact edge_blocks_majority op i l key rfl (closed _ edge)

theorem compiled_large_no_symmetric_ties {f : CNF Nat} {c : Clause Nat}
    (source : c ∈ f) (width : 3 ≤ c.length) :
    ¬ ∃ k,∀ t ∈ ClauseSelector.compile f,TableClosedBy (rule k) t := by
  rintro ⟨k,h⟩
  exact compiled_large_no_majority source width ⟨rule k,h⟩

private def binaryTies (v : Nat) : Value := if v%2 = 0 then none else some true

private theorem gate_binary_ties (sign : Bool) (key : Value) (ok : key ≠ some true) :
    checked (pointVote (some true,none)) (active ([],ClauseSelector.gates sign key)) = true := by
  rcases sign with _ | _ <;> rcases key with _ | (_ | _) <;> (first | contradiction | decide +kernel)

private theorem short_tag {c : Clause Nat} (len : c.length ≤ 2) {p : ClauseSelector.Tagged}
    (used : p ∈ ClauseSelector.tagged c) : p.2 ≠ some true := by
  rcases c with _ | ⟨a,_ | ⟨b,_ | ⟨d,tail⟩⟩⟩ <;> simp at len
  all_goals simp [ClauseSelector.tagged,palette] at used
  · rcases used with rfl
    simp
  · rcases used with rfl | rfl <;> simp

theorem compiled_short_symmetric_ties {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) :
    ∃ k,∀ t ∈ ClauseSelector.compile f,TableClosedBy (rule k) t := by
  refine ⟨binaryTies,?_⟩
  intro t ht
  obtain ⟨⟨c,i⟩,hc,fromBlock⟩ := List.mem_flatMap.mp ht
  rcases List.mem_cons.mp fromBlock with rfl | fromEdge
  · apply (constraints_exact (t := ClauseSelector.pin (c,i)) (by simp [ClauseSelector.pin]) binaryTies).mp
    simp [constraints,ClauseSelector.pin,trivial,eval]
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp fromEdge
    have length := width c (List.mem_iff_getElem?.mpr ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp hc⟩)
    have diff : ClauseSelector.selectorName i ≠ ClauseSelector.truthName p.1.1 := by
      unfold ClauseSelector.selectorName ClauseSelector.truthName
      omega
    have sel : binaryTies (ClauseSelector.selectorName i) = some true := by
      have mod : (2*i+1)%2 = 1 := by omega
      simp [binaryTies,ClauseSelector.selectorName,mod]
    have wire : binaryTies (ClauseSelector.truthName p.1.1) = none := by
      have mod : (2*p.1.1)%2 = 0 := by omega
      simp [binaryTies,ClauseSelector.truthName,mod]
    apply (table_closed_iff (t := ClauseSelector.edge i p) rfl diff binaryTies).mpr
    rw [sel,wire]
    exact gate_binary_ties p.1.2 p.2 (short_tag length hp)

theorem compiled_recognition_iff_two (f : CNF Nat) :
    recognizes (ClauseSelector.compile f) = true ↔ ∀ c ∈ f,c.length ≤ 2 := by
  rw [recognizes_exact (ClauseSelector.compile_rank f)]
  constructor
  · intro hit c used
    by_contra large
    exact compiled_large_no_symmetric_ties used (by omega) hit
  · exact compiled_short_symmetric_ties

theorem compiled_large_declines {f : CNF Nat} {c : Clause Nat}
    (source : c ∈ f) (width : 3 ≤ c.length) :
    decideSymmetric (ClauseSelector.compile f) = none := by
  cases ans : decideSymmetric (ClauseSelector.compile f) with
  | none => rfl
  | some b => exact (compiled_large_no_symmetric_ties source width
      (decideSymmetric_total.mp ⟨b,ans⟩).2).elim

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ties
