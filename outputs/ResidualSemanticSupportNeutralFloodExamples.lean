import ResidualSemanticSupportNeutralFloodNative

namespace CanonicalResidual.SemanticSupport.NeutralFlood

open Cslib.Logic.PL
open TwoTerminal (Names Ends flood mem_outside)

theorem removed_size (k : Nat) (f : CNF Nat) : (removed k f).length ≤ k * f.numVars ^ 2 := by
  have small : ∀ ns ∈ plans k f, ns.length ≤ k := by
    intro ns seen
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (show ns ∈ (TwoTerminal.endpointPairs f.distinctVars).map
      (offer k f) from seen)
    unfold offer
    dsimp only
    split
    · exact ((passes_iff ..).mp (by assumption)).1.2.2.1
    · simp
  have total : ∀ ls : List Names, (∀ ns ∈ ls, ns.length ≤ k) → ls.flatten.length ≤ k * ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons hd rest ih =>
      intro bound
      simpa only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm] using
        Nat.add_le_add (bound hd List.mem_cons_self) (ih (fun ns h => bound ns (List.mem_cons_of_mem _ h)))
  simpa only [removed,plans_length] using total (plans k f) small

private def equalityChain : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],[(1,false),(2,true)],[(1,true),(2,false)]]

theorem overlapping_control :
    passes 2 equalityChain 0 [1,2] = true ∧ passes 2 equalityChain 2 [0,1] = true ∧
      prepare 2 equalityChain = [] := by decide +kernel

private def forced : CNF Nat := [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false)]]

theorem forced_phase_control :
    Probe.scan 1 (pinned forced 0 [1] false) = true ∧
      Probe.scan 1 (pinned forced 0 [1] true) = false ∧
      prepare 1 forced = forced := by decide +kernel

private abbrev paddedControl := PairComponents.Barrier.pairedBlocks

private def controlProbes : List Ends := [(0,1),(1,0),(7,8),(8,7)]

private def trial (p : Ends) : Names := flood 6 paddedControl (p.1,p.1) p.2

private def rephasedWitness (port : Nat) (b : Bool) (v : Nat) : Bool :=
  let mask (x : Nat) := x % 7 == 1 || x % 7 == 3
  mask v ^^ (if v / 7 == port / 7 then b ^^ mask port else false)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 20000 in
private theorem control_empty : prepare 6 paddedControl = [] := by
  have layouts : (controlProbes.all (fun p => layout 6 paddedControl p.1 (trial p))) = true := by decide +kernel
  have witnesses (b : Bool) : (controlProbes.all (fun p =>
      (pinned paddedControl p.1 (trial p) b).eval (rephasedWitness p.1 b))) = true := by
    cases b <;> decide +kernel
  have active : (controlProbes.all ((TwoTerminal.endpointPairs paddedControl.distinctVars).contains)) = true :=
    by decide +kernel
  have covers : (paddedControl.distinctVars.all (controlProbes.flatMap trial).contains) = true :=
    by decide +kernel
  have included (p : Ends) (listed : p ∈ controlProbes) : trial p ⊆ removed 6 paddedControl := by
    have fit := (layout_iff ..).mp (List.all_eq_true.mp layouts p listed)
    have safe := (neutral_iff_pinned fit).mpr (fun b =>
      ⟨_,List.all_eq_true.mp (witnesses b) p listed⟩)
    have passesShape := (passes_iff ..).mpr ⟨fit,safe⟩
    have live := List.contains_iff_mem.mp (List.all_eq_true.mp active p listed)
    intro v inside
    apply List.mem_flatten.mpr
    refine ⟨offer 6 paddedControl p,List.mem_map_of_mem live,?_⟩
    change v ∈ (if passes 6 paddedControl p.1 (trial p) then trial p else [])
    simpa only [passesShape,↓reduceIte] using inside
  have full (v : Nat) (vLive : v ∈ paddedControl.distinctVars) : v ∈ removed 6 paddedControl := by
    have pooled := List.contains_iff_mem.mp (List.all_eq_true.mp covers v vLive)
    obtain ⟨p,listed,seen⟩ := List.mem_flatMap.mp pooled
    exact included p listed seen
  have noEmpty : [] ∉ paddedControl := by decide +kernel
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r hr
  obtain ⟨seen,away⟩ := mem_outside.mp hr
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (fun eq => noEmpty (eq ▸ seen))
  have used := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,seen,l.2,hl⟩)
  exact away l hl (full l.1 used)

theorem rephased_control :
    PairComponents.Barrier.solveWithDedup PairComponents.Barrier.pairedBlocks = none ∧
      prepare 6 PairComponents.Barrier.pairedBlocks = [] ∧
      solve 6 PairComponents.Barrier.pairedBlocks = some true := by
  have old := PairComponents.Barrier.distinct_control.2.2.2.2.2
  refine ⟨old,control_empty,?_⟩
  rw [solve,old,Option.orElse_none,control_empty]
  decide +kernel

end CanonicalResidual.SemanticSupport.NeutralFlood
