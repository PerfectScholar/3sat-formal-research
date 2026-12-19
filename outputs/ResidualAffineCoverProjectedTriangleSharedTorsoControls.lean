import ResidualAffineCoverProjectedTriangleSharedTorso
import ResidualAffineCoverProjectedTriangleSharedSplitControls
import ResidualAffineCoverProjectedTriangleSplitControls

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedTorso.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_mem)

set_option maxRecDepth 4600
set_option maxHeartbeats 600000

private def port (i : Fin 5) : Nat := 3*i.val + 1

private def row (i : Fin 5) (u w : Bool) : Clause Nat :=
  [(port i,true),(port i+1,u),(port i+2,w)]

private def sector (i : Fin 5) : CNF Nat :=
  [row i true true,row i true false,row i false true,row i false false]

private def core : CNF Nat := (List.finRange 5).flatMap sector

private def wires : CNF Nat := [[(1,true),(4,true)],[(4,true),(7,true)],[(7,true),(10,true)],[(10,true),(13,true)]]

private def base : CNF Nat := core ++ wires

private def low : Clause Nat := [(1,false),(4,false)]
private def high (rescued : Bool) : Clause Nat := [(4,rescued),(7,false)]

def forced (rescued : Bool) : CNF Nat :=
  base ++ [[(0,true),(1,false),(4,false)],[(0,false),(4,rescued),(7,false)]]

private theorem fixed (rescued bit : Bool) :
    (forced rescued).restrict 0 bit = base ++ [if bit then high rescued else low] := by
  cases rescued <;> cases bit <;> rfl

private theorem sector_subset (i : Fin 5) : sector i ⊆ core :=
  fun r hr => List.mem_flatMap.mpr ⟨i,by simp,hr⟩

private theorem wide (rescued : Bool) : ∀ r ∈ forced rescued,r.length ≤ 3 := by
  cases rescued <;> decide +kernel

private theorem sector_forces {i : Fin 5} {a : Nat → Bool} (model : (sector i).eval a = true) :
    a (port i) = true := by
  cases root : a (port i)
  · cases u : a (port i+1) <;> cases w : a (port i+2) <;>
      simp [sector,row,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,root,u,w] at model
  · rfl

private theorem reject_full : ¬ (forced false).Satisfiable := by
  rintro ⟨a,model⟩
  have holds := (CNF.eval_eq_true_iff ..).mp model
  have forcedAt (i : Fin 5) : a (port i) = true := by
    apply sector_forces
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      holds r (List.mem_append_left _ (List.mem_append_left _ (sector_subset i hr)))
  have first : a 1 = true := forcedAt 0
  have second : a 4 = true := forcedAt 1
  have third : a 7 = true := forcedAt 2
  cases pivot : a 0
  · have missed := holds [(0,true),(1,false),(4,false)] (List.mem_append_right _ List.mem_cons_self)
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,pivot,first,second] at missed
  · have missed := holds [(0,false),(4,false),(7,false)] (List.mem_append_right _ (by simp))
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,pivot,second,third] at missed

private theorem accept_rescued : (forced true).Satisfiable :=
  ⟨fun _ => true,by decide +kernel⟩

set_option maxRecDepth 21000 in
set_option maxHeartbeats 2600000 in
private theorem forced_summary (rescued : Bool) : ∃ summary,summarize (forced rescued,0) = some summary := by
  apply Option.isSome_iff_exists.mp
  cases rescued <;> decide +kernel

private theorem conclusion {f : CNF Nat} {v : Nat} {answer : Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (compiled : ∃ s,summarize (f,v) = some s)
    (correct : answer = true ↔ f.Satisfiable) : trial f v = some answer := by
  obtain ⟨result,hit⟩ := trial_total width compiled
  have eq : result = answer := Bool.eq_iff_iff.mpr ((trial_exact hit).trans correct.symm)
  exact eq ▸ hit

theorem single_projection_forced : trial (forced false) 0 = some false :=
  conclusion (wide false) (forced_summary false) ⟨fun h => Bool.false_ne_true h |>.elim,fun sat => (reject_full sat).elim⟩

theorem single_projection_rescued : trial (forced true) 0 = some true :=
  conclusion (wide true) (forced_summary true) ⟨fun _ => accept_rescued,fun _ => rfl⟩

set_option maxRecDepth 21000 in
set_option maxHeartbeats 2600000 in
private theorem switched_summary : ∃ summary,summarize (SharedSplit.Controls.switched,0) = some summary := by
  apply Option.isSome_iff_exists.mp
  decide +kernel

theorem switched_recovered : trial SharedSplit.Controls.switched 0 = some true := by
  have live := (SplitCover.trial_exact SharedSplit.Controls.separate_accepts).mp rfl
  have width : ∀ r ∈ SharedSplit.Controls.switched,r.length ≤ 3 := by decide +kernel
  exact conclusion width switched_summary ⟨fun _ => live,fun _ => rfl⟩

private theorem connectors_reach (rescued bit : Bool) {v : Nat}
    (active : v ∈ ((forced rescued).restrict 0 bit).distinctVars) :
    v ∈ Component.zone ((forced rescued).restrict 0 bit) (Component.links ((forced rescued).restrict 0 bit)) 1 := by
  rw [fixed] at active ⊢
  let g := base ++ [if bit then high rescued else low]
  let z := Component.zone g (Component.links g) 1
  change v ∈ z
  have wire {r : Clause Nat} (hr : r ∈ wires) : r ∈ g :=
    List.mem_append_left _ (List.mem_append_right _ hr)
  have first : 1 ∈ z := Component.zone_seed (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨[(1,true),(4,true)],wire (by decide),true,List.mem_cons_self⟩))
  have next {r : Clause Nat} (hr : r ∈ wires) {x y : Nat} (entry : (x,true) ∈ r)
      (exit : (y,true) ∈ r) (known : x ∈ z) : y ∈ z :=
    Component.zone_holds_row (wire hr) entry exit known
  have fourth : 4 ∈ z := next (r := [(1,true),(4,true)]) (by decide) (by decide) (by decide) first
  have seventh : 7 ∈ z := next (r := [(4,true),(7,true)]) (by decide) (by decide) (by decide) fourth
  have tenth : 10 ∈ z := next (r := [(7,true),(10,true)]) (by decide) (by decide) (by decide) seventh
  have last : 13 ∈ z := next (r := [(10,true),(13,true)]) (by decide) (by decide) (by decide) tenth
  have rootMem (w : Nat) (picked : w ∈ ([1,4,7,10,13] : List Nat)) : w ∈ z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at picked
    rcases picked with rfl | rfl | rfl | rfl | rfl <;> assumption
  have baseSeen : ∀ r ∈ base,∃ l ∈ r,l.1 ∈ ([1,4,7,10,13] : List Nat) := by decide +kernel
  obtain ⟨r,hr,b,inR⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp active)
  have hrG : r ∈ g := hr
  have containsRoot : ∃ l ∈ r,l.1 ∈ ([1,4,7,10,13] : List Nat) := by
    rcases List.mem_append.mp hr with sure | h
    · exact baseSeen r sure
    · obtain rfl := List.mem_singleton.mp h
      cases bit <;> cases rescued <;> decide +kernel
  obtain ⟨l,held,root⟩ := containsRoot
  exact Component.zone_holds_row hrG held inR (rootMem _ root)

theorem whole_cofactor_cover_lower {rescued bit : Bool} {xs : Names}
    (cover : SourceBackdoor.Cover (SourceBackdoor.supports ((forced rescued).restrict 0 bit)) xs) :
    5 ≤ xs.length := by
  classical
  have witness (i : Fin 5) : ∃ q ∈ (row i true true).map Prod.fst,q ∈ xs := by
    apply cover
    have inClause : row i true true ∈ (forced rescued).restrict 0 bit := by
      rw [fixed]
      exact List.mem_append_left _ (List.mem_append_left _ (sector_subset i List.mem_cons_self))
    exact SourceBackdoor.supports_mem.mpr ⟨_,inClause,rfl,rfl⟩
  have interval (i : Fin 5) {u : Nat} (atRow : u ∈ (row i true true).map Prod.fst) :
      port i ≤ u ∧ u ≤ port i + 2 := by
    simp only [row,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at atRow
    rcases atRow with eq | eq | eq <;> omega
  let chosen (i : Fin 5) := Classical.choose (witness i)
  have inj : Function.Injective chosen := by
    intro i j same
    have a := interval i (Classical.choose_spec (witness i)).1
    have b := interval j (Classical.choose_spec (witness j)).1
    change port i ≤ chosen i ∧ chosen i ≤ port i + 2 at a
    change port j ≤ chosen j ∧ chosen j ≤ port j + 2 at b
    exact Fin.ext (by unfold port at a b; omega)
  have sub : Finset.univ.image chosen ⊆ xs.toFinset := by
    intro u seen
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp seen
    exact List.mem_toFinset.mpr (Classical.choose_spec (witness i)).2
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at card
  exact card.trans (List.toFinset_card_le _)

private theorem forced_cofactor_unsat (bit : Bool) : ¬ ((forced false).restrict 0 bit).Satisfiable := by
  rintro ⟨a,holds⟩
  exact reject_full ⟨_,(CNF.eval_restrict ..).symm.trans holds⟩

private theorem no_cofactor_reply (bit : Bool) : SplitCover.component ((forced false).restrict 0 bit) = none := by
  have notEmpty : [] ∉ (forced false).restrict 0 bit := by rw [fixed]; cases bit <;> decide +kernel
  apply SplitCover.Controls.no_local_reply notEmpty (forced_cofactor_unsat bit)
  intro p used
  have eq := SplitCover.Controls.complete_piece notEmpty (h := 1)
    (fun _ active => connectors_reach false bit active) used
  have none : SplitCover.choose ((forced false).restrict 0 bit) = none := by
    apply (SourceBackdoor.search_none_iff ..).mpr
    rintro ⟨xs,cover,small⟩
    have tooLarge := whole_cofactor_cover_lower cover
    omega
  rw [eq]
  unfold SplitCover.leaf
  split <;> simp [none]

theorem separate_covers_abstain : SplitCover.trial (forced false) 0 = none := by
  rw [SplitCover.trial,no_cofactor_reply false,no_cofactor_reply true]
  rfl

private theorem three_original_ports :
    ∃ b ∈ SourceTorso.regions (ternary (forced false)),
      3 ≤ (SourceTorso.boundary (SourceTorso.binaryRows (forced false)).distinctVars b).length := by
  let f := forced false
  let t := ternary f
  let a : Clause Nat := [(0,true),(1,false),(4,false)]
  let c : Clause Nat := [(0,false),(4,false),(7,false)]
  have ha : a ∈ t := ternary_mem.mpr ⟨List.mem_append_right _ List.mem_cons_self,rfl⟩
  have hc : c ∈ t := ternary_mem.mpr ⟨List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩
  have one : (1,false) ∈ a := by decide
  obtain ⟨b,hb,p1⟩ := SourceTorso.region_cover (CNF.mem_vars.mpr ⟨a,ha,false,one⟩)
  have loc := TwoTerminal.mem_local.mpr ⟨ha,(1,false),one,p1⟩
  have p4 : 4 ∈ b := SourceTorso.region_closed hb loc (l := (4,false)) (by decide : (4,false) ∈ a)
  have loc2 := TwoTerminal.mem_local.mpr ⟨hc,(4,false),by decide,p4⟩
  have p7 : 7 ∈ b := SourceTorso.region_closed hb loc2 (l := (7,false)) (by decide : (7,false) ∈ c)
  have listed (w : Nat) (h : w ∈ ([1,4,7] : Names)) : w ∈ (SourceTorso.binaryRows f).distinctVars := by
    have wiresSubset : wires ⊆ SourceTorso.binaryRows f := by
      intro r hr
      have cap : ∀ r ∈ wires,r.length ≤ 2 := by decide +kernel
      exact SourceTorso.mem_binary.mpr ⟨List.mem_append_left _ (List.mem_append_right _ hr),cap _ hr⟩
    have live : ∀ v ∈ ([1,4,7] : Names), v ∈ wires.vars := by decide +kernel
    obtain ⟨r,hr,bit,onWire⟩ := CNF.mem_vars.mp (live w h)
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,wiresSubset hr,bit,onWire⟩)
  have subset : ([1,4,7] : Names) ⊆ SourceTorso.boundary (SourceTorso.binaryRows f).distinctVars b := by
    intro v present
    refine SourceTorso.boundary_mem.mpr ⟨?_,listed v present⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl | rfl <;> assumption
  exact ⟨b,hb,(by decide : ([1,4,7] : Names).Nodup).length_le_of_subset subset⟩

theorem original_torso_abstains : SourceTorso.attempt (forced false) = none := by
  have quiet : SourceTorso.compile (forced false) = none := by
    cases found : SourceTorso.compile (forced false) with
    | none => rfl
    | some g =>
      have ⟨_,ready,_⟩ := SourceTorso.compile_spec found
      obtain ⟨b,hb,large⟩ := three_original_ports
      have okay := List.all_eq_true.mp ready _ (List.mem_map_of_mem hb)
      have small := (SourceTorso.packet_iff.mp okay).1
      change (SourceTorso.boundary (SourceTorso.binaryRows (forced false)).distinctVars b).length ≤ 2 at small
      exfalso
      omega
  simp only [SourceTorso.attempt,quiet,Option.map_none]

theorem rescue_uses_same_summary : summarize (forced false,0) = summarize (forced true,0) := by
  have same : parts (forced false,0) = parts (forced true,0) := rfl
  exact congrArg (SourceTorso.compileParts []) same

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedTorso.Controls
