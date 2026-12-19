import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFocusNative

/-! A surplus of rows in a small variable block makes the block reachable. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4900

structure SurplusBlock (f : CNF Nat) (v : Nat) where
  indices : List Nat
  names : List Nat
  indicesDistinct : indices.Nodup
  surplus : names.length < indices.length
  inRange : ∀ i ∈ indices,i < f.length
  containsVariable : ∀ i ∈ indices,v ∈ (f.getD i []).map Prod.fst
  containedScope : ∀ i ∈ indices,(f.getD i []).map Prod.fst ⊆ names

def SurplusCovered (f : CNF Nat) : Prop :=
  ∀ v ∈ f.vars,Nonempty (SurplusBlock f v)

private theorem background (f : CNF Nat) : XORSAT.Satisfiable (fromCNF f).1 :=
  ⟨fun _ => false,by simp [fromCNF,AffineSystem.Holds]⟩

private theorem trackAt (f : CNF Nat) (i : Nat) :
    (fromCNF f).2.getD i [] = (f.getD i []).map literalCell :=
  List.getD_map f [] (fun c : Clause Nat => c.map literalCell)

private theorem equation_normal (f : CNF Nat) (i j : Nat) (bound : j < (f.getD i []).length) :
    (equationAt (fromCNF f) (i,j)).vars = [(f.getD i [])[j].1] := by
  unfold equationAt
  change ((offers ((fromCNF f).2.getD i [])).getD j ⟨[],false⟩).vars = _
  rw [trackAt]
  have side : j < (offers ((f.getD i []).map literalCell)).length := by
    simpa [offers,denial] using bound
  rw [List.getD_eq_getElem _ _ side]
  simp [offers,denial,equality,literalCell,off,signal,AffineWidthTwo.negate]

private theorem choice_variable {f : CNF Nat} {p : Pick} {i : Nat}
    (offered : p ∈ choices (fromCNF f) i) :
    ∃ l ∈ f.getD i [],(equationAt (fromCNF f) p).vars = [l.1] := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp offered
  have bound : j < (f.getD i []).length := by
    simpa only [trackAt,List.length_map] using List.mem_range.mp hj
  exact ⟨_,List.getElem_mem bound,equation_normal f i j bound⟩

private theorem variable_choice {f : CNF Nat} {i v : Nat} (used : v ∈ (f.getD i []).map Prod.fst) :
    ∃ p ∈ choices (fromCNF f) i,(equationAt (fromCNF f) p).vars = [v] := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
  obtain ⟨j,bound,rfl⟩ := List.mem_iff_getElem.mp hl
  refine ⟨(i,j),List.mem_map.mpr ⟨j,List.mem_range.mpr ?_,rfl⟩,equation_normal f i j bound⟩
  rwa [trackAt,List.length_map]

private theorem free_same_normal {h es : Equations} {e w : Eqn} (same : e.vars = w.vars) :
    free h es e = free h es w := by simp only [free,same]

private theorem free_blocked_by_mem {h es : Equations} {e : Eqn} (has : e ∈ es) :
    free h es e = false :=
  (blocked_iff ..).mpr (fun _ _ kill => kill e has)

private def variableBasis (names : List Nat) : Equations :=
  names.map (fun v => ⟨[v],false⟩)

theorem block_deficit {f : CNF Nat} {v : Nat} (block : SurplusBlock f v) :
    RankDeficit (fromCNF f) block.indices (variableBasis block.names) := by
  refine ⟨block.indicesDistinct,by simpa [variableBasis] using block.surplus,?_⟩
  intro i site p hp
  obtain ⟨l,hl,normal⟩ := choice_variable hp
  have loc := block.containedScope i site (List.mem_map_of_mem (f := Prod.fst) hl)
  have basis : (⟨[l.1],false⟩ : Eqn) ∈ variableBasis block.names := List.mem_map_of_mem loc
  exact (free_same_normal normal).trans (free_blocked_by_mem basis)

theorem block_has_unmatched {f : CNF Nat} {v : Nat} (block : SurplusBlock f v)
    {old : Picks} (chosen : Selection (fromCNF f) old) :
    ∃ i ∈ block.indices,i ∈ unmatched (fromCNF f) old := by
  classical
  by_contra absent
  apply deficit_excludes (background f) (block_deficit block) chosen
  intro i hi
  by_contra inOld
  apply absent
  exact ⟨i,hi,mem_unmatched.mpr ⟨by simpa [fromCNF] using block.inRange i hi,inOld⟩⟩

private theorem variable_is_in_formula {f : CNF Nat} {p : Pick}
    (listed : p ∈ catalog (fromCNF f)) (cl : Literal Nat) (has : cl ∈ f.getD p.1 []) :
    cl.1 ∈ f.vars := by
  obtain ⟨r,hr,chosen⟩ := List.mem_flatMap.mp listed
  have index := choices_source chosen
  rw [index] at has
  have room : r < f.length := by simpa [fromCNF] using List.mem_range.mp hr
  rw [List.getD_eq_getElem f [] room] at has
  exact CNF.mem_vars.mpr ⟨_,List.getElem_mem room,cl.2,has⟩

private theorem reached_pick {f : CNF Nat} (blocks : SurplusCovered f) {old : Picks}
    (selected : Selection (fromCNF f) old) {p : Pick} (used : p ∈ old) :
    Reached (allEdges (fromCNF f) old) (unmatched (fromCNF f) old) p.1 := by
  let q := fromCNF f
  have listed := selected.inCatalog p used
  obtain ⟨l,site,pNormal⟩ := choice_variable (catalog_choice listed)
  obtain ⟨block⟩ := blocks l.1 (variable_is_in_formula listed l site)
  obtain ⟨r,hr,seed⟩ := block_has_unmatched block selected
  obtain ⟨fresh,hf,fNormal⟩ := variable_choice (block.containsVariable r hr)
  have normal : (equationAt q fresh).vars = (equationAt q p).vars := fNormal.trans pNormal.symm
  have ambient := background f
  have independent := (independence_exact ..).mpr ⟨ambient,selected.independent⟩
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp used
  have source : (rowsAt q old)[j]? = some (equationAt q p) := by simp [rowsAt,slot]
  have freed : free q.1 (rowsAt q (old.eraseIdx j)) (equationAt q p) = true := by
    simpa [rowsAt,List.eraseIdx_map] using free_erase_coordinate independent source
  have full : free q.1 (rowsAt q old) (equationAt q fresh) = false :=
    (free_same_normal normal).trans (free_blocked_by_mem (List.mem_map_of_mem used))
  have swap : free q.1 (rowsAt q (old.eraseIdx j)) (equationAt q fresh) = true :=
    (free_same_normal normal).trans freed
  have edge : (fresh,some p.1) ∈ allEdges q old :=
    all_hop.mpr ⟨choices_catalog hf,full,p,j,slot,rfl,swap⟩
  have root : Reached (allEdges q old) (unmatched q old) fresh.1 :=
    (choices_source hf).symm ▸ Reached.seed seed
  exact Reached.next edge root rfl

theorem covered_rows_keep_all {f : CNF Nat} (coverage : SurplusCovered f) {old : Picks}
    (selected : Selection (fromCNF f) old) : focusRows (fromCNF f) old = List.range f.length := by
  have size : (fromCNF f).2.length = f.length := by simp [fromCNF]
  unfold focusRows
  rw [size]
  apply List.filter_eq_self.mpr
  intro i used
  have room := List.mem_range.mp used
  apply (focusMarks_exact ..).mpr
  by_cases included : i ∈ old.map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp included
    exact reached_pick coverage selected hp
  · exact .seed (mem_unmatched.mpr ⟨by simpa only [size] using room,included⟩)

theorem covered_fixes_reducer {f : CNF Nat} (coverage : SurplusCovered f) :
    reduceCNFFocused f = f := by
  have all := covered_rows_keep_all coverage (sweep_state (background f)).selected
  change (focusRows (fromCNF f) (sweep (fromCNF f))).map (fun i => f.getD i []) = f
  rw [all]
  refine List.ext_getElem (by simp) ?_
  intro i lhs rhs
  simp only [List.getElem_map,List.getElem_range]
  exact List.getD_eq_getElem f [] rhs

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed
