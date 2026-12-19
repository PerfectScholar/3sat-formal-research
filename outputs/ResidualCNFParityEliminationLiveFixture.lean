import ResidualCNFParityEliminationLive

/-! An observed gate retains its inputs while arbitrarily many downstream gates are deleted. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL

def visibleGate : Binding := (2,0,1)

def unusedChain (n : Nat) : List Binding :=
  (List.range n).map fun i => (i+3,0,i+2)

def mixedDefinitions (n : Nat) : List Binding := visibleGate :: unusedChain n

def observedUnit : CNF Nat := [[(2,true)]]

def liveFixture (n : Nat) : CNF Nat := header (mixedDefinitions n) ++ observedUnit

theorem mixed_ordered (n : Nat) :
    ∀ d ∈ mixedDefinitions n, d.2.1 < d.2.2 ∧ d.2.2 < d.1 := by
  intro d used
  rcases List.mem_cons.mp used with rfl | tail
  · decide
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp tail
    change 0 < i+2 ∧ i+2 < i+3
    omega

private theorem mixed_unique (n : Nat) : UniqueOutputs (mixedDefinitions n) := by
  let defs := mixedDefinitions n
  have keys : (defs.map Prod.fst).Nodup := by
    simp only [defs,mixedDefinitions,List.map_cons,unusedChain,List.map_map,Function.comp_def]
    change (2 :: (List.range n).map (fun i => i+3)).Nodup
    refine List.nodup_cons.mpr ⟨?_,List.Nodup.map (fun a b h => by omega) List.nodup_range⟩
    intro used
    obtain ⟨j,_,same⟩ := List.mem_map.mp used
    omega
  intro d used
  cases found : lookup defs d.1 with
  | none => have conflict := List.find?_eq_none.mp found d used; simp at conflict
  | some b =>
    have hit := List.find?_some (p := fun g : Binding => g.1 == d.1) found
    have same := List.inj_on_of_nodup_map keys (List.mem_of_find?_eq_some found) used (beq_iff_eq.mp hit)
    rw [same]

private theorem header_width (defs : List Binding) (r : Clause Nat) (used : r ∈ header defs) :
    r.length = 3 := by
  obtain ⟨d,_,which⟩ := List.mem_flatMap.mp used
  simp only [PolarityProjection.xorRows,List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl | rfl | rfl <;> rfl

private theorem strip_unit (n : Nat) : strip (mixedDefinitions n) (liveFixture n) = observedUnit := by
  unfold strip liveFixture
  rw [List.filter_append]
  have head : (header (mixedDefinitions n)).filter (fun r => !(header (mixedDefinitions n)).contains r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [used]
  have absent : [(2,true)] ∉ header (mixedDefinitions n) := by
    intro found
    have width := header_width _ _ found
    simp at width
  rw [head,List.nil_append]
  simp [observedUnit,absent]

private theorem discover_fixture (n : Nat) : discover (liveFixture n) = mixedDefinitions n := by
  unfold discover liveFixture
  rw [List.flatMap_append,seeds_header _ (mixed_ordered n)]
  change ((mixedDefinitions n) ++ []).filter (bindingPresent (header (mixedDefinitions n) ++ observedUnit)) = _
  rw [List.append_nil]
  apply List.filter_eq_self.mpr
  intro d used
  apply (bindingPresent_iff ..).mpr
  intro r found
  obtain ⟨g,one,row⟩ := List.mem_flatMap.mp found
  have same := List.mem_singleton.mp one
  subst g
  exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨d,used,row⟩))

theorem visible_needed (n : Nat) :
    ∀ v, v ∈ neededNames (mixedDefinitions n) (strip (mixedDefinitions n) (liveFixture n)).vars ↔
      v ∈ ([0,1,2] : List Nat) := by
  let defs := mixedDefinitions n
  let keep := ([0,1,2] : List Nat)
  let base := (strip defs (liveFixture n)).vars
  have ports : PortsEarlier defs := fun d hd =>
    ⟨(mixed_ordered n d hd).1.trans (mixed_ordered n d hd).2,(mixed_ordered n d hd).2⟩
  have initial : base = [2] := by
    change (strip (mixedDefinitions n) (liveFixture n)).vars = [2]
    rw [strip_unit]
    rfl
  have closed : ClosedUnderInputs defs keep := by
    intro d used marked
    rcases List.mem_cons.mp used with rfl | tail
    · simp [visibleGate,keep]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp tail
      simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at marked
      change i+3 = 0 ∨ i+3 = 1 ∨ i+3 = 2 at marked
      omega
  have close := neededNames_least defs base ports
  have seen : 2 ∈ neededNames defs base := close.1 (by simp [initial])
  have inputs := close.2.1 visibleGate (by simp [defs,mixedDefinitions]) seen
  have coversBase : base ⊆ keep := by
    intro x hx
    rw [initial] at hx
    obtain rfl := List.mem_singleton.mp hx
    simp [keep]
  intro v
  refine ⟨fun found => close.2.2 keep coversBase closed found,?_⟩
  intro used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact inputs.1
  · exact inputs.2
  · exact seen

theorem hidden_fixture (n : Nat) : hiddenDefinitions (mixedDefinitions n) (liveFixture n) = unusedChain n := by
  let marked := neededNames (mixedDefinitions n) (strip (mixedDefinitions n) (liveFixture n)).vars
  have outputSeen : marked.contains visibleGate.1 = true :=
    List.contains_iff_mem.mpr ((visible_needed n 2).mpr (by simp))
  change (visibleGate :: unusedChain n).filter (fun d => !marked.contains d.1) = unusedChain n
  simp only [List.filter_cons,outputSeen,Bool.not_true]
  apply List.filter_eq_self.mpr
  intro d used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  have no : i+3 ∉ marked := by
    intro hit
    have included := (visible_needed n _).mp hit
    simp at included
  simp [no]

private theorem visible_rows_disjoint (n : Nat) (r : Clause Nat) (used : r ∈ header [visibleGate]) :
    r ∉ header (unusedChain n) := by
  intro same
  obtain ⟨d,inChain,row⟩ := List.mem_flatMap.mp same
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp inChain
  have output : ∃ b, (i+3,b) ∈ r := by
    simp only [PolarityProjection.xorRows,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl | rfl | rfl
    · exact ⟨false,by simp⟩
    · exact ⟨true,by simp⟩
    · exact ⟨true,by simp⟩
    · exact ⟨false,by simp⟩
  obtain ⟨b,lit⟩ := output
  simp [header,visibleGate,PolarityProjection.xorRows] at used
  rcases used with rfl | rfl | rfl | rfl <;> simp at lit

theorem dropUnused_liveFixture (n : Nat) :
    dropUnused (liveFixture n) = header [visibleGate] ++ observedUnit := by
  have earlier : PortsEarlier (mixedDefinitions n) := fun d hd =>
    ⟨(mixed_ordered n d hd).1.trans (mixed_ordered n d hd).2,(mixed_ordered n d hd).2⟩
  unfold dropUnused
  rw [discover_fixture,drop_hidden_eq_strip earlier (mixed_unique n),hidden_fixture]
  have shape : liveFixture n = header [visibleGate] ++ header (unusedChain n) ++ observedUnit := by
    simp [liveFixture,mixedDefinitions,header]
  rw [shape,strip,List.filter_append,List.filter_append]
  have keep : (header [visibleGate]).filter (fun r => !(header (unusedChain n)).contains r) = header [visibleGate] :=
    List.filter_eq_self.mpr (fun r used => by simp [visible_rows_disjoint n r used])
  have remove : (header (unusedChain n)).filter (fun r => !(header (unusedChain n)).contains r) = [] :=
    List.filter_eq_nil_iff.mpr (fun r used => by simp [used])
  have absent : [(2,true)] ∉ header (unusedChain n) := by
    intro used
    have width := header_width _ _ used
    simp at width
  rw [keep,remove]
  simp [observedUnit,absent]

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.dropUnused_liveFixture
