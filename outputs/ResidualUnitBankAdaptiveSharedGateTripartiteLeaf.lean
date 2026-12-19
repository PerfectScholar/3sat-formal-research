import ResidualUnitBankAdaptiveSharedGateTripartiteHardness
import ResidualHornPairLinearFixtures

/-! The same padded family also declines at the ordinary terminal entry. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support)
open PhaseJoin.Cofactor.HornBlock
open SemanticSupport
open ProjectionWidth

set_option maxHeartbeats 1900000

private def orientationObstruction : CNF Nat := [row 2 0,row 2 6,row 4 4,row 7 4,row 7 6]

private theorem obstruction_inside : orientationObstruction ⊆ table := by
  have all : ∀ r ∈ orientationObstruction, r ∈ table := by decide +kernel
  exact fun _ hr => all _ hr

set_option maxRecDepth 12000 in
private theorem obstruction_no_orientation : ¬ Orientation.Renamable orientationObstruction := by
  have refutes : TwoSAT.solve (Orientation.checks orientationObstruction) = false := by decide +kernel
  exact fun horn => Bool.false_ne_true (refutes.symm.trans ((Orientation.solve_checks _).mpr horn))

private theorem relabel_horn (name : Nat → Nat) (r : Clause Nat) :
    (r.relabel name).IsHorn ↔ r.IsHorn := by
  have same : ((r.relabel name).filter Prod.snd).length = (r.filter Prod.snd).length := by
    induction r with
    | nil => rfl
    | cons l rest ih =>
      change (((name l.1,l.2) :: Clause.relabel name rest).filter Prod.snd).length =
        ((l :: rest).filter Prod.snd).length
      cases sign : l.2 <;> simp [sign,ih]
  simp only [Clause.IsHorn,same]

private theorem no_horn_with_gadget {f : CNF Nat} {v : Nat} (inside : gadget v ⊆ f) : ¬ Orientation.Renamable f := by
  rintro ⟨mask,horn⟩
  apply obstruction_no_orientation
  refine ⟨mask ∘ address v,?_⟩
  intro r listed
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp listed
  have has : q.relabel (address v) ∈ f := inside (List.mem_map_of_mem (obstruction_inside hq))
  have rowHorn := horn _ (List.mem_map_of_mem (f := PolarityChange.row mask) has)
  have commute : PolarityChange.row mask (q.relabel (address v)) =
      (PolarityChange.row (mask ∘ address v) q).relabel (address v) := by
    simp [PolarityChange.row,PolarityChange.lit,Clause.relabel,List.map_map,Function.comp_def]
  rw [commute] at rowHorn
  exact (relabel_horn _ _).mp rowHorn

private theorem empty_relative {v : Nat} {m : ParityReach.Mark} (used : m ∈ HornPair.relative [] v) :
    m = (v,false) := by
  have reaches := HornPair.relative_iff.mp used
  cases reaches with
  | start seen => exact List.mem_singleton.mp seen
  | step _ edge =>
    have impossible := (ParityReach.adjacent_iff ..).mp edge
    simp at impossible

private theorem assignment_no_edges (f : CNF Nat) (v : Nat) : HornPair.assignmentAt f [] v = (v,false) := by
  let marks := HornPair.relative [] v
  let pick := HornPair.pick marks f.distinctVars
  have same : pick.getD v = v := by
    cases found : pick with
    | none => rfl
    | some u =>
      have cover := List.find?_some (p := HornPair.covered marks) found
      rcases Bool.or_eq_true_iff.mp cover with no | yes
      · exact congrArg Prod.fst (empty_relative (List.contains_iff_mem.mp no))
      · exact congrArg Prod.fst (empty_relative (List.contains_iff_mem.mp yes))
  have noFlip : marks.contains (v,true) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have impossible := congrArg Prod.snd (empty_relative (List.contains_iff_mem.mp found))
    contradiction
  change (pick.getD v,marks.contains (pick.getD v,true)) = _
  rw [same,noFlip]

private theorem quotient_dedup {f : CNF Nat} (linear : HornPair.LinearThree f) :
    BinaryQuotient.prepare f = f.dedup := by
  have noBinary : SignedSaturation.smallRows f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [(linear.1 r hr).1]
  have noEdge : BinaryQuotient.edges f = [] := by
    have empty : CommonQuotient.active ([],[]) = [] := rfl
    simp [BinaryQuotient.edges,BinaryQuotient.background,noBinary,CommonQuotient.plan,empty]
  have rename : SignedPropagationSubstitution.rename (HornPair.assignmentAt f []) = id := by
    funext l
    simp [SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue,assignment_no_edges]
  have namesUnique {r : Clause Nat} (hr : r ∈ f) : (r.map Prod.fst).Nodup := by
    obtain ⟨size,names⟩ := linear.1 r hr
    have same : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by
      change (support r).card = (r.map Prod.fst).length
      simpa only [List.length_map,size] using names
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp same
  have noTaut : ∀ r ∈ f, !SignedPropagationSubstitution.tautology r = true := by
    intro r hr
    cases taut : SignedPropagationSubstitution.tautology r with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨l,hl,opp⟩ := List.any_eq_true.mp taut
      have hk := List.contains_iff_mem.mp opp
      have unique := namesUnique hr
      have eq := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique l hl _ hk rfl
      obtain ⟨v,b⟩ := l
      cases b <;> simp [PropagationRepair.opposite] at eq
  have quotient : HornPair.quotientWith f [] = f := by
    simpa [HornPair.quotientWith,SignedPropagationSubstitution.rewrite,rename] using
      (List.filter_eq_self.mpr noTaut)
  have clean : HornPair.clean f = f := by
    unfold HornPair.clean
    have each : ∀ r ∈ f, r.dedup = id r := fun _ hr =>
      List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (namesUnique hr))
    simpa using (List.map_congr_left each : f.map List.dedup = f.map id)
  simp [BinaryQuotient.prepare,BinaryQuotient.contract,noEdge,quotient,clean]

theorem padded_leaf_declines {f : CNF Nat} (linear : HornPair.LinearThree f) (nonempty : f ≠ []) :
    leaf (pad f) = none := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f nonempty
  have extra : ∃ v ∈ f.distinctVars, gadget v ⊆ pad f := by
    have size := (linear.1 r hr).1
    have hasLit : r ≠ [] := by intro nil; simp [nil] at size
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r hasLit
    have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    exact ⟨l.1,live,gadget_in_pad live⟩
  obtain ⟨v,_,inside⟩ := extra
  have notNarrow : ¬ (∀ q ∈ pad f, q.length ≤ 2) := by
    intro size
    have placed : r.relabel home ∈ pad f := List.mem_append_left _ (List.mem_map_of_mem hr)
    have shorter := size _ placed
    have three := ((pad_linear linear).1 _ placed).1
    omega
  have notHorn : ¬ Orientation.Renamable (pad f) := no_horn_with_gadget inside
  have inQuot : gadget v ⊆ BinaryQuotient.prepare (pad f) := by
    rw [quotient_dedup (pad_linear linear)]
    exact fun _ h => List.mem_dedup.mpr (inside h)
  have notQuot : ¬ Orientation.Renamable (BinaryQuotient.prepare (pad f)) := no_horn_with_gadget inQuot
  cases hit : leaf (pad f) with
  | none => rfl
  | some b =>
    have cover := (leaf_covered (pad f)).mp (by rw [hit]; rfl)
    exact (cover.elim notNarrow (fun h => h.elim notHorn notQuot)).elim

theorem padded_run_declines {f : CNF Nat} (linear : HornPair.LinearThree f) (nonempty : f ≠ []) :
    run (pad f) = none := by
  rw [run,normalized_pad_fixed linear]
  exact padded_leaf_declines linear nonempty

theorem reduce_declines (f : CNF Nat) : run (reduce f) = none := by
  have shape := PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.reduce_linear f
  exact padded_run_declines shape.1 shape.2

def declinedSAT : Set (CNF Nat) := {f | Fixed f ∧ run f = none ∧ f.Satisfiable}

theorem declined_complete : NPComplete encCNF declinedSAT := by
  have lower : NPHard encCNF declinedSAT := EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => by
    change f ∈ EUThreeSAT ↔ Fixed (reduce f) ∧ run (reduce f) = none ∧ (reduce f).Satisfiable
    simp only [reduce_fixed,reduce_declines,true_and]
    exact (reduce_exact f).symm⟩
  have upper : PolyTimeReducible encCNF encCNF declinedSAT fixedSAT := by
    refine ⟨fun f => if run f == none then f else ([[]] : CNF Nat),
      (beq run_poly (const none)).ite id' (const [[]]),?_⟩
    intro f
    cases eq : run f <;> simp [declinedSAT,fixedSAT,eq,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨upper.mem_NP fixed_complete.1,lower⟩

theorem matched_controls :
    (pad HornPair.exampleSat).Satisfiable ∧ ¬(pad HornPair.exampleUnsat).Satisfiable ∧
      run (pad HornPair.exampleSat) = none ∧ run (pad HornPair.exampleUnsat) = none := by
  exact ⟨(pad_sat _).mpr HornPair.example_sat,fun good => HornPair.example_unsat ((pad_sat _).mp good),
    padded_run_declines HornPair.example_sat_linear (by decide +kernel),
    padded_run_declines HornPair.example_linear (by decide +kernel)⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.Tripartite
