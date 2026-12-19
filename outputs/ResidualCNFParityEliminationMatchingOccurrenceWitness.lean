import ResidualCNFParityEliminationMatchingOccurrenceWires

/-! After the original slots and assignment are specified, the cycle slots extend them uniquely. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
  (Copy cycles split_copy_scope)

set_option maxHeartbeats 2700000
set_option maxRecDepth 12300

theorem unique_witness_extension {f : CNF Nat} {p : Positions f} {a : Nat → Bool}
    (good : SlotAgreement f p a) :
    ∃! full : Positions f.toThreeOccurrence,
      prefixPositions f full = p ∧ SlotAgreement f.toThreeOccurrence full (a ∘ Prod.fst) := by
  classical
  let g := f.toThreeOccurrence
  have chooseSlot (i : Fin g.length) : ∃ j : Fin g[i.val].length,
      a g[i.val][j.val].1.1 = g[i.val][j.val].2 ∧
      ∀ s : Fin f.length, prefixIndex f s = i → j.val = (p s).val := by
    rcases split_row_cases f i with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · let j := Fin.cast (prefix_size f s).symm (p s)
      have identifies : Prod.map Prod.fst id g[(prefixIndex f s).val][j.val] = selected p s :=
        prefix_literal f s j
      have left := congrArg (fun l : Literal Nat => l.1) identifies
      have right := congrArg (fun l : Literal Nat => l.2) identifies
      refine ⟨j,(congrArg a left).trans ((good s).trans right.symm),?_⟩
      intro t eq
      have same : t = s := Fin.ext (congrArg (fun i : Fin g.length => i.val) eq)
      subst t
      rfl
    · have inCycle : g[(cycleIndex f s).val] ∈ cycles f :=
        (split_cycle_row f s).symm ▸ List.getElem_mem s.isLt
      obtain ⟨j,truth,_⟩ := wire_unique_true inCycle a
      refine ⟨j,truth,?_⟩
      intro t eq
      have size := congrArg (fun i : Fin g.length => i.val) eq
      change t.val = f.length + s.val at size
      have bound := t.isLt
      omega
  let full : Positions g := fun i => (chooseSlot i).choose
  have prefixMatch : prefixPositions f full = p := by
    funext s
    exact Fin.ext ((chooseSlot (prefixIndex f s)).choose_spec.2 s rfl)
  have agree : SlotAgreement g full (a ∘ Prod.fst) := fun i => (chooseSlot i).choose_spec.1
  refine ⟨full,⟨prefixMatch,agree⟩,?_⟩
  rintro other ⟨pre,accepted⟩
  funext i
  rcases split_row_cases f i with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · have one := congrFun pre s
    have two := congrFun prefixMatch s
    exact Fin.ext (congrArg (fun j : Fin f[s.val].length => j.val) (one.trans two.symm))
  · have inCycle : g[(cycleIndex f s).val] ∈ cycles f :=
      (split_cycle_row f s).symm ▸ List.getElem_mem s.isLt
    obtain ⟨j,_,unique⟩ := wire_unique_true inCycle a
    exact (unique _ (accepted (cycleIndex f s))).trans (unique _ (agree (cycleIndex f s))).symm

theorem recovered_assignment_unique {f : CNF Nat} {full : Positions f.toThreeOccurrence}
    {a b : Nat → Bool} (first : SlotAgreement f.toThreeOccurrence full (a ∘ Prod.fst))
    (second : SlotAgreement f.toThreeOccurrence full (b ∘ Prod.fst)) :
    ∀ v ∈ f.vars, a v = b v := by
  intro v used
  rw [←CNF.map_fst_vars_occurrenceClauses] at used
  obtain ⟨copy,here,rfl⟩ := List.mem_map.mp used
  have all := wire_names_exact first
  have picked : copy ∈ wireNames f full := List.mem_toFinset.mp (all.symm ▸ List.mem_toFinset.mpr here)
  obtain ⟨i,_,eq⟩ := List.mem_map.mp picked
  have aa := first (cycleIndex f i)
  have bb := second (cycleIndex f i)
  change a (selected full (cycleIndex f i)).1.1 = (selected full (cycleIndex f i)).2 at aa
  change b (selected full (cycleIndex f i)).1.1 = (selected full (cycleIndex f i)).2 at bb
  rw [eq] at aa bb
  exact aa.trans bb.symm

private def renumberIndex {V W : Type} (f : CNF V) (name : V → W) (i : Fin f.length) : Fin (f.relabel name).length :=
  ⟨i.val,by simp [CNF.relabel]⟩

private theorem renumber_row {V W : Type} (f : CNF V) (name : V → W) (i : Fin f.length) :
    (f.relabel name)[(renumberIndex f name i).val] = (f[i.val]).relabel name := by
  change ((f.map (Clause.relabel name)))[i.val] = _
  rw [List.getElem_map]

private theorem renumber_width {V W : Type} (f : CNF V) (name : V → W) (i : Fin f.length) :
    (f.relabel name)[(renumberIndex f name i).val].length = f[i.val].length := by
  have eq := congrArg List.length (renumber_row f name i)
  simpa only [Clause.relabel,List.length_map] using eq

def pullSlots {V W : Type} (f : CNF V) (name : V → W) (p : Positions (f.relabel name)) : Positions f :=
  fun i => Fin.cast (renumber_width f name i) (p (renumberIndex f name i))

theorem pullSlots_reads {V W : Type} (f : CNF V) (name : V → W) (p : Positions (f.relabel name)) (i : Fin f.length) :
    selected p (renumberIndex f name i) = Prod.map name id (selected (pullSlots f name p) i) := by
  let j := (p (renumberIndex f name i)).val
  have row := renumber_row f name i
  have atK : j < f[i.val].length := (pullSlots f name p i).isLt
  have eq := congrArg (fun r : Clause W => r[j]?) row
  change (f.relabel name)[(renumberIndex f name i).val][j]? =
    (f[i.val].map (Prod.map name id))[j]? at eq
  rw [List.getElem?_eq_getElem (p (renumberIndex f name i)).isLt,List.getElem?_map,
    List.getElem?_eq_getElem atK] at eq
  exact Option.some.inj eq

theorem pullSlots_compatible {V W : Type} (f : CNF V) (name : V → W) {p : Positions (f.relabel name)}
    (safe : CompatibleSlots (f.relabel name) p) : CompatibleSlots f (pullSlots f name p) := by
  intro i j equal
  have a := pullSlots_reads f name p i
  have b := pullSlots_reads f name p j
  have agree := safe (renumberIndex f name i) (renumberIndex f name j)
  rw [a,b] at agree
  exact agree (congrArg name equal)

theorem numbered_witness_uses_all {f : CNF Nat} (width : WidthThree f) :
    ∀ p : Positions (toThreeSATThree f), CompatibleSlots (toThreeSATThree f) p →
      ∀ v ∈ (toThreeSATThree f).vars, ∃ i, (selected p i).1 = v := by
  rw [numbered_split width]
  intro p good v hv
  let g := f.toThreeOccurrence
  let name := ThreeSATThree.numberCopy
  let raw := pullSlots g name p
  have coherent : CompatibleSlots f.toThreeOccurrence raw := pullSlots_compatible g name good
  obtain ⟨a,fit,_⟩ := split_witness_recovers coherent
  rw [CNF.vars_relabel] at hv
  obtain ⟨copy,appears,relabelEq⟩ := List.mem_map.mp hv
  have originally := (split_copy_scope f).mp (CNF.mem_distinctVars.mpr appears)
  have inWires := List.mem_toFinset.mp ((wire_names_exact fit).symm ▸ List.mem_toFinset.mpr originally)
  obtain ⟨i,_,key⟩ := List.mem_map.mp inWires
  have read := pullSlots_reads g name p (cycleIndex f i)
  have var : (selected p (renumberIndex g name (cycleIndex f i))).1 =
      name (selected raw (cycleIndex f i)).1 := congrArg (fun l : Literal Nat => l.1) read
  exact ⟨_,var.trans ((congrArg name key).trans relabelEq)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
