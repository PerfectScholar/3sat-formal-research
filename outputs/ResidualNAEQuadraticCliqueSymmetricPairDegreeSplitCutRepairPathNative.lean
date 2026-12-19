import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairPathNonnegative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCollapse
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitEnumeration

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev D := encDemand
private abbrev Ds := encDemands
private abbrev W := encWire
private abbrev Ws := encWires
private abbrev G := encNetwork
private abbrev J := encPair D U

theorem path_network_poly : ComputableInPolyTime pathNetwork Ds G := by
  let ix := zipIdx D
  let uid := unary_to_binary.comp (snd D U)
  let readDemand := uid.prod (fst D U).fst'
  let code := snd Ds J
  let length := (length_list_binary D).comp (fst Ds J)
  let a := unary_to_binary.comp code.snd'
  let b := binary_add' a (const 1)
  let inside := binary_lt' b length
  let active := filterWithInput (test := fun (xs : Stations) (p : (Nat × Nat) × Nat) =>
    decide (p.2+1 < xs.length)) ix inside
  let wire : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => ((p.2,p.2+1),p.1.2)) J W :=
    (uid.prod (binary_add' uid (const 1))).prod (fst D U).snd'
  exact ((map readDemand).comp ix).prod ((map wire).comp active)

theorem check_prefixes_poly : ComputableInPolyTime checkPrefixes Ds encBool := by
  let network := path_network_poly.comp (fst Ds U)
  let members := TerminalSpines.Native.binary_range_from_unary (snd Ds U)
  let verify := bool_not.comp (check_cut_poly.comp (network.prod members))
  exact allWithInput (test := fun (xs : Stations) i => !checkCut (pathNetwork xs,List.range i))
    (unary_range' (length_list D)) verify

theorem accepted_path_collapse {xs : Stations} {m : Model} (nonempty : 0 < xs.length)
    (load : demandInside m (initialSide xs.length) = (pathNetwork xs).1)
    (accept : checkPrefixes xs = true) (threshold : Int) :
    (∃ s, Ternary s ∧ energy m s+penalty (pathNetwork xs).2 s < threshold) ↔
      ∃ s, Ternary s ∧ energy (collapse m (initialSide xs.length) 0) s < threshold := by
  have inside : WireInside (pathNetwork xs).2 (initialSide xs.length) := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    have room : p.2+1 < xs.length := of_decide_eq_true (List.mem_filter.mp hp).2
    exact ⟨decide_eq_true (show p.2 < xs.length by omega),decide_eq_true room⟩
  have ready := (check_all_path_prefixes_exact xs).mp accept
  have pays : CutPays (demandInside m (initialSide xs.length)) (pathNetwork xs).2 := load.symm ▸ ready
  exact cut_pays_collapse_strict (inside := initialSide xs.length) (root := 0)
    (decide_eq_true nonempty) inside pays threshold

theorem matched_path_controls :
    checkPrefixes [(1,2),(1,2),(1,2),(1,0)] = true ∧
    checkPrefixes [(1,2),(1,1),(1,2),(1,0)] = false := by decide

private abbrev B := TerminalSpines.Native.encCharge
private abbrev Bs := encList B
private abbrev C := encCoupling
private abbrev Cs := encList C
private abbrev M := TerminalSpines.Native.encModel
abbrev encPathCollapseInput := encPair M Ds

private theorem demand_rows_poly : ComputableInPolyTime demandRows M Ds := by
  let load := (fst N encIntBin).prod (intBin_natAbs.comp (snd N encIntBin))
  let ds := (map load).comp (fst Bs Cs)
  let b := snd M C
  let weight := binary_mul' (const 2) (intBin_natAbs.comp b.snd')
  let a := b.fst'.fst'.prod weight
  let c := b.fst'.snd'.prod weight
  let bs := flatMapWithInput (f := fun (_ : Model) (r : Coupling) =>
    [(r.1.1,2*r.2.natAbs),(r.1.2,2*r.2.natAbs)]) (snd Bs Cs) (cons' a (cons' c (const [])))
  exact listAppend' ds bs

private theorem collapse_initial_poly :
    ComputableInPolyTime (fun p : Nat × Model => collapse p.2 (initialSide p.1) 0) (encPair U M) M := by
  let P := encPair U M
  let m := snd U M
  have rename : ComputableInPolyTime (fun p : (Nat × Model) × Nat => collapseName (initialSide p.1.1) 0 p.2)
      (encPair P N) N := by
    let limit := unary_to_binary.comp (fst P N).fst'
    let v := snd P N
    exact (binary_lt' v limit).ite (const 0) v
  let d := snd P B
  let unit := (rename.comp ((fst P B).prod d.fst')).prod d.snd'
  let b := snd P C
  let left := rename.comp ((fst P C).prod b.fst'.fst')
  let right := rename.comp ((fst P C).prod b.fst'.snd')
  let bs := mapWithInput (f := fun (p : Nat × Model) (r : Coupling) =>
    ((collapseName (initialSide p.1) 0 r.1.1,collapseName (initialSide p.1) 0 r.1.2),r.2)) m.snd'
    ((left.prod right).prod b.snd')
  let ds := mapWithInput (f := fun (p : Nat × Model) (r : Nat × Int) =>
    (collapseName (initialSide p.1) 0 r.1,r.2)) m.fst' unit
  exact ds.prod bs

def tryPathCollapse (p : Model × Stations) : Option Model :=
  if !p.2.isEmpty && (demandInside p.1 (initialSide p.2.length) == (pathNetwork p.2).1) && checkPrefixes p.2 then
    some (collapse p.1 (initialSide p.2.length) 0)
  else none

theorem try_path_collapse_poly : ComputableInPolyTime tryPathCollapse encPathCollapseInput (encOption M) := by
  let P := encPathCollapseInput
  let model := fst M Ds
  let stations := snd M Ds
  let above := (length_list_binary D).comp (fst P D).snd'
  let scope := filterWithInput (test := fun (p : Model × Stations) (d : Nat × Nat) =>
    initialSide p.2.length d.1) (demand_rows_poly.comp model) (binary_lt' (snd P D).fst' above)
  let fits := beq scope (path_network_poly.comp stations).fst'
  let present := bool_not.comp ((listIsEmpty' D).comp stations)
  let accepted := bool_and' (bool_and' present fits) (check_prefixes_poly.comp stations)
  let size := (length_list D).comp stations
  let rewrite := collapse_initial_poly.comp (size.prod model)
  exact accepted.ite ((optionSome M).comp rewrite) (const none)

theorem try_path_collapse_exact {p : Model × Stations} {out : Model} (hit : tryPathCollapse p = some out)
    (threshold : Int) :
    (∃ s, Ternary s ∧ energy p.1 s+penalty (pathNetwork p.2).2 s < threshold) ↔
      ∃ s, Ternary s ∧ energy out s < threshold := by
  unfold tryPathCollapse at hit
  split at hit
  next guard =>
    obtain ⟨both,checked⟩ := Bool.and_eq_true_iff.mp guard
    obtain ⟨nonempty,load⟩ := Bool.and_eq_true_iff.mp both
    have room : 0 < p.2.length := by
      cases h : p.2 <;> simp [h] at nonempty ⊢
    rw [← Option.some.inj hit]
    exact accepted_path_collapse room (beq_iff_eq.mp load) checked threshold
  next => cases hit

theorem zero_capacity_path_controls :
    checkPrefixes [(0,0),(1,0)] = true ∧ checkPrefixes [(1,0),(1,0)] = false := by decide

theorem path_collapse_entry_controls :
    let m : Model := ([(0,1),(1,1),(2,1),(3,1),(4,3)],[])
    tryPathCollapse (m,[(1,2),(1,2),(1,2),(1,0)]) = some ([(0,1),(0,1),(0,1),(0,1),(4,3)],[]) ∧
    tryPathCollapse (m,[(1,2),(1,1),(1,2),(1,0)]) = none ∧
    tryPathCollapse (m,[(2,2),(1,2),(1,2),(1,0)]) = none := by decide

#print axioms path_network_poly
#print axioms check_prefixes_poly
#print axioms accepted_path_collapse
#print axioms matched_path_controls
#print axioms zero_capacity_path_controls
#print axioms try_path_collapse_poly
#print axioms try_path_collapse_exact
#print axioms path_collapse_entry_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
