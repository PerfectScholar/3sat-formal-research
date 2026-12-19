import ResidualPhaseRelativeBorderPortChainMerge
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Relabel

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse

open Cslib.Logic.PL Cslib.Complexity
open NeutralCycle (Gate)
open ThreeSATThree (numberCopy numberCopy_injective)

def clauseCopies (f : CNF Nat) : CNF Nat := f.occurrenceClauses.relabel numberCopy

def cycleCopies (f : CNF Nat) (v : Nat) : CNF Nat :=
  (CNF.implicationCycle (f.occurrenceCopies v)).relabel numberCopy

def cycleRegion (f : CNF Nat) (v : Nat) : List Gate := merge ((cycleCopies f v).map bundle)

def raw (f : CNF Nat) : Network :=
  (clauseCopies f).map bundle ++ f.distinctVars.map (cycleRegion f)

def occurrenceCheck (f : CNF Nat) : Bool := f.vars.all fun v => decide (f.vars.count v≤3)

theorem occurrenceCheck_iff (f : CNF Nat) :
    occurrenceCheck f=true ↔ ∀ v, f.vars.count v≤3 := by
  simp only [occurrenceCheck,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun h v => ?_,fun h v _ => h v⟩
  by_cases used : v∈f.vars
  · exact h v used
  · simp [List.count_eq_zero.mpr used]

def compile (f : CNF Nat) : Network :=
  if widthCheck f && occurrenceCheck f then raw f else [bundle []]

def exteriorUse (net : Network) (v : Nat) : Nat :=
  (net.filter fun gs => decide (v∈freePorts gs)).length

def Valid (net : Network) : Prop :=
  (∀ gs∈net, gs.length≤36 ∧ (freePorts gs).card≤3 ∧ (∀g∈gs, g.1≠g.2.1) ∧
    ∀ v, useCount gs v≤3) ∧ ∀ v, exteriorUse net v≤2

private theorem clauseCopies_width {f : CNF Nat} (h : ∀ r∈f, r.length≤3) :
    ∀ r∈clauseCopies f, r.length≤3 := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have len : s.length∈f.map List.length := by
    rw [← CNF.map_length_occurrenceClauses]
    exact List.mem_map_of_mem hs
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp len
  simpa [Clause.relabel,← eq] using h t ht

private theorem cycleCopies_width (f : CNF Nat) (v : Nat) :
    ∀ r∈cycleCopies f v, r.length≤3 := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  simp [Clause.relabel,CNF.length_of_mem_implicationCycle _ hs]

private theorem cycleCopies_length (f : CNF Nat) (v : Nat) :
    (cycleCopies f v).length=f.vars.count v := by
  simp [cycleCopies,CNF.relabel,CNF.length_occurrenceCopies]

private theorem copies_of_cycle_port {f : CNF Nat} {v x : Nat} (hx : x∈freePorts (cycleRegion f v)) :
    ∃ copy∈f.occurrenceCopies v, numberCopy copy=x := by
  obtain ⟨gs,hs,hx⟩ := merge_port hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  have inRow := List.mem_toFinset.mp (bundle_ports_subset r hx)
  have inCycle : x ∈ (cycleCopies f v).vars := by
    simp only [CNF.vars,List.map_flatten]
    exact List.mem_flatten.mpr ⟨r.map Prod.fst,List.mem_map_of_mem hr,inRow⟩
  rw [cycleCopies,CNF.vars_relabel] at inCycle
  obtain ⟨copy,used,eq⟩ := List.mem_map.mp inCycle
  have pos := List.count_pos_iff.mpr used
  rw [CNF.count_vars_implicationCycle] at pos
  exact ⟨copy,List.count_pos_iff.mp (by omega),eq⟩

private theorem cycleRegion_bounds (f : CNF Nat) (v : Nat) (count : f.vars.count v≤3) :
    (cycleRegion f v).length≤36 ∧ (freePorts (cycleRegion f v)).card≤3 ∧
      (∀g∈cycleRegion f v, g.1≠g.2.1) ∧ ∀ x, useCount (cycleRegion f v) x≤3 := by
  have subs : freePorts (cycleRegion f v) ⊆ ((f.occurrenceCopies v).map numberCopy).toFinset := by
    intro x hx
    obtain ⟨copy,present,eq⟩ := copies_of_cycle_port hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨copy,present,eq⟩)
  refine ⟨?_,(Finset.card_le_card subs).trans ((List.toFinset_card_le _).trans ?_),?_,fun x => ?_⟩
  · have limit := merge_length_le ((cycleCopies f v).map bundle) 12 (fun gs hg => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
      exact bundle_size (cycleCopies_width f v r hr))
    simp only [List.length_map,cycleCopies_length] at limit
    exact limit.trans (by omega)
  · simpa [CNF.length_occurrenceCopies] using count
  · apply merge_distinct
    intro gs hg
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
    exact bundle_distinct r
  · apply merge_count_le
    intro gs hg
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
    exact bundle_atMostThree r

private theorem exteriorUse_bundles (f : CNF Nat) (x : Nat) :
    exteriorUse (f.map bundle) x≤f.vars.count x := by
  induction f with
  | nil => simp [exteriorUse,CNF.vars]
  | cons r rest ih =>
    rw [show CNF.vars (r::rest) = r.map Prod.fst ++ CNF.vars rest by
      simp [CNF.vars,List.flatten_cons,List.map_append],List.count_append]
    simp only [exteriorUse,List.map_cons,List.filter_cons,decide_eq_true_eq]
    split_ifs with hit
    · rw [List.length_cons]
      have pos := List.count_pos_iff.mpr (List.mem_toFinset.mp (bundle_ports_subset r hit))
      change ((rest.map bundle).filter fun gs => decide (x∈freePorts gs)).length ≤
        (CNF.vars rest).count x at ih
      omega
    · exact ih.trans (Nat.le_add_left _ _)

private theorem exteriorUse_clauseCopies (f : CNF Nat) (x : Nat) :
    exteriorUse ((clauseCopies f).map bundle) x≤1 := by
  have distinct : (clauseCopies f).vars.Nodup := by
    rw [clauseCopies,CNF.vars_relabel]
    exact (CNF.nodup_vars_occurrenceClauses f).map numberCopy_injective
  exact (exteriorUse_bundles _ _).trans ((List.nodup_iff_count_le_one.mp distinct) x)

private theorem cycle_port_unique {f : CNF Nat} {v w x : Nat}
    (hv : x∈freePorts (cycleRegion f v)) (hw : x∈freePorts (cycleRegion f w)) : v=w := by
  obtain ⟨a,ha,na⟩ := copies_of_cycle_port hv
  obtain ⟨b,hb,nb⟩ := copies_of_cycle_port hw
  have eq := numberCopy_injective (na.trans nb.symm)
  subst b
  have va : a.1=v := by simpa using (List.mem_filter.mp ha).2
  have wa : a.1=w := by simpa using (List.mem_filter.mp hb).2
  exact va.symm.trans wa

private theorem exteriorUse_cycles (f : CNF Nat) (x : Nat) :
    exteriorUse (f.distinctVars.map (cycleRegion f)) x≤1 := by
  let hits := f.distinctVars.filter fun v => decide (x∈freePorts (cycleRegion f v))
  have distinct : hits.Nodup := (CNF.nodup_distinctVars f).filter _
  have one : hits.toFinset.card≤1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    exact cycle_port_unique
      (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ha)).2)
      (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hb)).2)
  rw [List.toFinset_card_of_nodup distinct] at one
  simpa [exteriorUse,List.filter_map,Function.comp_def,hits] using one

theorem raw_exteriorUse (f : CNF Nat) (x : Nat) : exteriorUse (raw f) x≤2 := by
  have first := exteriorUse_clauseCopies f x
  have second := exteriorUse_cycles f x
  simp only [exteriorUse,raw,List.filter_append,List.length_append] at *
  omega

theorem raw_valid (f : CNF Nat) (width : ∀ r∈f, r.length≤3)
    (count : ∀ v, f.vars.count v≤3) : Valid (raw f) := by
  refine ⟨fun gs used => ?_,raw_exteriorUse f⟩
  rcases List.mem_append.mp used with clause | cycle
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp clause
    have short := clauseCopies_width width r hr
    exact ⟨(bundle_size short).trans (by decide),bundle_freePorts short,bundle_distinct r,bundle_atMostThree r⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp cycle
    exact cycleRegion_bounds f v (count v)

theorem compile_valid (f : CNF Nat) : Valid (compile f) := by
  unfold compile
  split
  · rename_i pass
    simp only [Bool.and_eq_true] at pass
    obtain ⟨w,o⟩ := pass
    exact raw_valid f ((widthCheck_iff _).mp w) ((occurrenceCheck_iff _).mp o)
  · refine ⟨fun gs hg => ?_, fun v => (List.length_filter_le _ _).trans (by decide)⟩
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨(bundle_size (by decide)).trans (by decide),bundle_freePorts (by decide),
      bundle_distinct [],bundle_atMostThree []⟩

theorem raw_point (f : CNF Nat) (a : Nat → Bool) :
    (∀ gs∈raw f, region a gs) ↔ f.toThreeOccurrence.eval (a ∘ numberCopy)=true := by
  simp only [raw,List.forall_mem_append,List.forall_mem_map,bundle_exact,cycleRegion,
    merge_exact,clauseCopies,cycleCopies,CNF.toThreeOccurrence,
    CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff]
  simp only [CNF.eval_eq_true_iff,CNF.relabel,List.forall_mem_map,Clause.eval_relabel]

theorem raw_exact (f : CNF Nat) : Feasible (raw f) ↔ f.Satisfiable := by
  refine (exists_congr (raw_point f)).trans ?_
  have exactness := (CNF.satisfiable_relabel numberCopy_injective f.toThreeOccurrence).trans
    (CNF.satisfiable_toThreeOccurrence f)
  simpa only [CNF.Satisfiable,CNF.eval_relabel] using exactness

theorem compile_exact (f : CNF Nat) : Feasible (compile f) ↔ f∈ThreeSATThree := by
  have guard : (widthCheck f && occurrenceCheck f)=true ↔
      (∀r∈f, r.length≤3) ∧ (∀v, f.vars.count v≤3) := by
    rw [Bool.and_eq_true,widthCheck_iff,occurrenceCheck_iff]
  change Feasible (compile f) ↔ _ ∧ _ ∧ f.Satisfiable
  rw [← and_assoc,← guard]
  by_cases pass : (widthCheck f && occurrenceCheck f)=true
  · simp [compile,pass,raw_exact]
  · simp [compile,pass,Feasible,bundle_exact,Clause.eval_nil]

abbrev Input := {net : Network // Valid net}

def boundarySAT : Set Input := {net | Feasible net.val}

def encodeInput : Input ↪ List Bool := (Function.Embedding.subtype _).trans encodeNet

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse
