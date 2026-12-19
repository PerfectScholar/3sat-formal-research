import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegions
import ResidualConsequenceClosureNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source)
open ConsequenceClosure (shortWords mem_shortWords)

abbrev PortInput := Form × Ports.Ends

def templateRows {limit : Nat} (g : OrientedWire limit) : Form := g.gadget.rows.map rowOfNames

def templateNames {limit : Nat} (g : OrientedWire limit) : List Nat :=
  (g.gadget.portA :: g.gadget.portB :: Pivot.names (templateRows g)).dedup

def templateAlphabet (p : PortInput) : List Nat := (p.2.1 :: p.2.2 :: Pivot.names p.1).dedup

def mappedPorts (p : Ports.Ends) (x y : Nat) : Bool :=
  (x == p.1 && y == p.2) || (x == p.2 && y == p.1)

theorem mappedPorts_exact (p : Ports.Ends) (x y : Nat) :
    mappedPorts p x y = true ↔ (x = p.1 ∧ y = p.2) ∨ (x = p.2 ∧ y = p.1) := by
  simp only [mappedPorts,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]

def templateTest {limit : Nat} (g : OrientedWire limit) (p : PortInput) (word : List Nat) : Bool :=
  let ρ := Batch.lookup ((templateNames g).zip word)
  mappedPorts p.2 (ρ g.gadget.portA) (ρ g.gadget.portB) &&
    (templateRows g).all (fun r => p.1.contains (Pivot.rename ρ r))

def recognizeWire {limit : Nat} (g : OrientedWire limit) (p : PortInput) : Bool :=
  (shortWords (templateAlphabet p) (templateNames g).length).any (templateTest g p)

theorem recognizeWire_equal {limit : Nat} {g : OrientedWire limit} {p : PortInput}
    (known : recognizeWire g p = true) {a : Nat → Bool} (model : Source p.1 a) : a p.2.1 = a p.2.2 := by
  obtain ⟨word,_,hit⟩ := List.any_eq_true.mp known
  let ρ := Batch.lookup ((templateNames g).zip word)
  obtain ⟨ports,rows⟩ := Bool.and_eq_true_iff.mp hit
  have sound : Source (templateRows g) (a ∘ ρ) := by
    intro r used
    exact model _ (List.contains_iff_mem.mp (List.all_eq_true.mp rows r used))
  have equal : a (ρ g.gadget.portA) = a (ρ g.gadget.portB) := g.equalPorts _ sound
  dsimp only [ρ] at equal
  rcases (mappedPorts_exact ..).mp ports with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb] at equal
    exact equal
  · rw [ha,hb] at equal
    exact equal.symm

private theorem lookup_zip (keys : List Nat) (fn : Nat → Nat) {v : Nat} (seen : v ∈ keys) :
    Batch.lookup (keys.zip (keys.map fn)) v = fn v := by
  induction keys with
  | nil => exact (List.not_mem_nil seen).elim
  | cons x tail ih =>
    by_cases h : x = v
    · subst x
      simp [Batch.lookup]
    · have later := (List.mem_cons.mp seen).resolve_left (Ne.symm h)
      simpa [Batch.lookup,h] using ih later

theorem recognizeWire_of_embedding {limit : Nat} {g : OrientedWire limit} {p : PortInput}
    {fn : Nat → Nat}
    (ends : (fn g.gadget.portA = p.2.1 ∧ fn g.gadget.portB = p.2.2) ∨
      (fn g.gadget.portA = p.2.2 ∧ fn g.gadget.portB = p.2.1))
    (span : ∀ r ∈ templateRows g, Pivot.rename fn r ∈ p.1) : recognizeWire g p = true := by
  let word := (templateNames g).map fn
  have included : word ⊆ templateAlphabet p := by
    intro n used
    obtain ⟨k,live,rfl⟩ := List.mem_map.mp used
    apply List.mem_dedup.mpr
    simp only [templateNames,List.mem_dedup,List.mem_cons] at live
    rcases live with rfl | rfl | active
    · rcases ends with ⟨ha,_⟩ | ⟨ha,_⟩
      · simp [ha]
      · simp [ha]
    · rcases ends with ⟨_,hb⟩ | ⟨_,hb⟩
      · simp [hb]
      · simp [hb]
    · obtain ⟨r,hr,hk⟩ := List.mem_flatMap.mp active
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,span r hr,?_⟩))
      change fn k ∈ Names (Pivot.rename fn r)
      rw [names_rename]
      exact List.mem_map_of_mem hk
  have candidate : word ∈ shortWords (templateAlphabet p) (templateNames g).length :=
    mem_shortWords.mpr ⟨by simp [word],included⟩
  apply List.any_eq_true.mpr
  refine ⟨word,candidate,?_⟩
  let ρ := Batch.lookup ((templateNames g).zip word)
  have value (n : Nat) (live : n ∈ templateNames g) : ρ n = fn n := lookup_zip _ _ live
  have aUsed : g.gadget.portA ∈ templateNames g := by simp [templateNames]
  have bUsed : g.gadget.portB ∈ templateNames g := by simp [templateNames]
  change (mappedPorts p.2 (ρ g.gadget.portA) (ρ g.gadget.portB) &&
    (templateRows g).all (fun r => p.1.contains (Pivot.rename ρ r))) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(mappedPorts_exact ..).mpr ?_,List.all_eq_true.mpr ?_⟩
  · rwa [value _ aUsed,value _ bUsed]
  · intro r used
    have agrees (n : Nat) (seen : n ∈ Names r) : ρ n = fn n := by
      apply value
      exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨r,used,seen⟩)))
    obtain ⟨x,y,z⟩ := r
    have eq : Pivot.rename ρ (x,y,z) = Pivot.rename fn (x,y,z) := by
      unfold Pivot.rename
      rw [agrees x (by simp [Names,Pivot.rowNames]),agrees y (by simp [Names,Pivot.rowNames]),
        agrees z (by simp [Names,Pivot.rowNames])]
    rw [eq]
    exact List.contains_iff_mem.mpr (span _ used)

def inspectWire {limit : Nat} (g : OrientedWire limit) (input : Query × Ports.Ends) : Option Query :=
  let inside := Ports.Bundle.gathered input.1 input.2
  let rows := Ports.body input.1.1 inside
  if !rows.isEmpty && recognizeWire g (rows,input.2) then
    some (Ports.Closure.summarized input.1 input.2 inside false) else none

theorem inspectWire_facts {limit : Nat} {g : OrientedWire limit} {q out : Query} {p : Ports.Ends}
    (found : inspectWire g (q,p) = some out) :
    let inside := Ports.Bundle.gathered q p
    Ports.body q.1 inside ≠ [] ∧ recognizeWire g (Ports.body q.1 inside,p) = true ∧
      out = Ports.Closure.summarized q p inside false := by
  unfold inspectWire at found
  dsimp only at found
  split at found
  · rename_i go
    obtain ⟨nonempty,matchRows⟩ := Bool.and_eq_true_iff.mp go
    exact ⟨by simpa using nonempty,matchRows,(Option.some.inj found).symm⟩
  · cases found

theorem inspectWire_pinned {limit : Nat} {g : OrientedWire limit} {q out : Query} {p : Ports.Ends}
    (found : inspectWire g (q,p) = some out) : Pinned out ↔ Pinned q := by
  obtain ⟨_,good,rfl⟩ := inspectWire_facts found
  apply Ports.Bundle.forced_pinned (Ports.Bundle.gathered_check q p)
  rintro ⟨a,valid,yes,no⟩
  exact Bool.noConfusion (yes.symm.trans ((recognizeWire_equal good valid).trans no))

theorem inspectWire_shrinks {limit : Nat} {g : OrientedWire limit} {q out : Query} {p : Ports.Ends}
    (found : inspectWire g (q,p) = some out) : out.1.length < q.1.length := by
  obtain ⟨nonempty,_,rfl⟩ := inspectWire_facts found
  exact Ports.Closure.summarized_length (answer := false) nonempty

def selectWire {limit : Nat} (g : OrientedWire limit) (q : Query) : Option Query :=
  (Ports.Closure.pairs (Ports.Closure.keys q)).findSome? fun p => inspectWire g (q,p)

theorem selectWire_pinned {limit : Nat} {g : OrientedWire limit} {q out : Query}
    (found : selectWire g q = some out) : Pinned out ↔ Pinned q := by
  obtain ⟨p,_,one⟩ := List.exists_of_findSome?_eq_some found
  exact inspectWire_pinned one

theorem selectWire_shrinks {limit : Nat} {g : OrientedWire limit} {q out : Query}
    (found : selectWire g q = some out) : out.1.length < q.1.length := by
  obtain ⟨p,_,one⟩ := List.exists_of_findSome?_eq_some found
  exact inspectWire_shrinks one

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
