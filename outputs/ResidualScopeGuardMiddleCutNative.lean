import ResidualScopeGuardMiddleCut
import ResidualScopeGuardImplicationTableNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev A := encPair L L
private abbrev O := GuardImplicationTable.encOracle
private abbrev T := encPair C A
private abbrev P := encPair C (encPair C C)
private abbrev Q := GuardManyChains.encInstance
private abbrev AS := encList A

set_option maxHeartbeats 850000

private theorem touches_poly : ComputableInPolyTime (fun p : Anchors × Clause Nat => touches p.1 p.2) (encPair A R) B := by
  let X := encPair A R
  let ends := (fst X L).fst'
  let v := (snd X L).fst'
  have left := anyWithInput (test := fun (p : Anchors × Clause Nat) l => l.1 == p.1.1.1)
    (snd A R) (beq v ends.fst'.fst')
  have right := anyWithInput (test := fun (p : Anchors × Clause Nat) l => l.1 == p.1.2.1)
    (snd A R) (beq v ends.snd'.fst')
  exact bool_or' left right

private theorem incident_poly : ComputableInPolyTime incident T C := by
  let p := fst T R
  exact filterWithInput (test := fun (p : Trial) c => touches p.2 c) (fst C A)
    (touches_poly.comp (p.snd'.prod (snd T R)))

private theorem exterior_poly : ComputableInPolyTime exterior T C := by
  let p := fst T R
  exact filterWithInput (test := fun (p : Trial) c => !touches p.2 c) (fst C A)
    (bool_not.comp (touches_poly.comp (p.snd'.prod (snd T R))))

private theorem bit_poly (p : Bool) : ComputableInPolyTime (fun l => bit l p) L B := by
  cases p
  · exact bool_not.comp (snd N B)
  · exact snd N B

private theorem restrict_poly : ComputableInPolyTime (fun p : CNF Nat × Lit => p.1.restrict p.2.1 p.2.2)
    (encPair C L) C := by
  unfold CNF.restrict
  fun_prop

theorem section_poly (l r : Bool) : ComputableInPolyTime (fun p => sectionAt p l r) T C := by
  let p := snd C A
  let x := p.fst'
  let y := p.snd'
  have left := restrict_poly.comp (incident_poly.prod (x.fst'.prod ((bit_poly l).comp x)))
  exact restrict_poly.comp (left.prod (y.fst'.prod ((bit_poly r).comp y)))

theorem prepare_poly : ComputableInPolyTime prepare T P :=
  (section_poly false true).prod ((section_poly true true).prod (section_poly false false))

private theorem neg_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem ban_poly : ComputableInPolyTime ban A R :=
  cons' (fst L L) (cons' (neg_poly.comp (snd L L)) (const []))

private theorem entailRow_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Clause Nat => entailRow p.1 p.2)
    (encPair O R) B := by
  let source := fst O R
  let row := snd O R
  have access (i : Nat) := (EUThreeSAT.computableInPolyTime_literalAt i).comp row
  have n := (length_list L).comp row
  have nil := decide_eq' n (const 0)
  have single := decide_eq' n (const 1)
  have last := single.ite (access 0) (access 1)
  have ask := GuardImplicationTable.precedes_poly.comp (source.prod ((neg_poly.comp (access 0)).prod last))
  have program := nil.ite source.fst' ask
  exact program.of_enc_eq (fun p => by cases h : p.2 <;> simp [entailRow,clauseHead,h])

theorem entail_poly : ComputableInPolyTime entail (encPair C C) B := by
  let X := encPair O C
  have check := allWithInput (test := fun (p : GuardImplicationTable.Oracle × CNF Nat) r => entailRow p.1 r)
    (snd O C) (entailRow_poly.comp ((fst X R).fst'.prod (snd X R)))
  have inputs := (GuardImplicationTable.build_poly.comp (fst C C)).prod (snd C C)
  exact check.comp inputs

theorem covered_poly : ComputableInPolyTime (fun p : CNF Nat × Phases => covered p.1 p.2) (encPair C P) B := by
  let base := fst C P
  let phases := snd C P
  have unary : ComputableInPolyTime units C B := computableInPolyTime_all_length_le 1
  have proofTest := entail_poly.comp ((listAppend' base phases.fst').prod (CrossingProjection.resolve_poly.comp phases.snd'))
  exact bool_and' (unary.comp phases.fst') (bool_and' (unary.comp phases.snd'.fst') (bool_and' (unary.comp phases.snd'.snd') proofTest))

theorem removable_poly : ComputableInPolyTime removable T B := by
  let c := snd C A
  have distinct := bool_not.comp (decide_eq' c.fst'.fst' c.snd'.fst')
  have frame : ComputableInPolyTime GuardFactor.frame C C := filter (unary_le' (length_list L) (const 2))
  exact bool_and' distinct (covered_poly.comp ((frame.comp exterior_poly).prod prepare_poly))

theorem add_poly : ComputableInPolyTime (fun p : Trial => add p.1 p.2) T C := by
  let current := fst C A
  have fresh := ban_poly.comp (snd C A)
  have unchanged := bool_or' (contains current fresh) (bool_not.comp removable_poly)
  exact unchanged.ite current (cons' fresh current)

private theorem candidates_poly : ComputableInPolyTime candidates Q AS := by
  have pair := (EUThreeSAT.computableInPolyTime_literalAt 0).prod (EUThreeSAT.computableInPolyTime_literalAt 1)
  have choose := filter (decide_eq' (length_list L) (const 2))
  exact (map pair).comp (choose.comp (snd C C))

theorem schedule_poly : ComputableInPolyTime schedule Q AS := by
  have items := ComputableInPolyTime.range.comp (length_list A)
  have words := flatMapWithInput (f := fun (ps : List Anchors) (_ : Nat) => ps) items (fst AS U)
  exact words.comp candidates_poly

private def budget (p : GuardManyChains.Instance) : Nat := (C ((candidates p).map ban)).length

private theorem grows_at_most (p : GuardManyChains.Instance) (f : CNF Nat) (q : Anchors) (used : q ∈ schedule p) :
    (C (add f q)).length ≤ (C f).length + budget p := by
  have candidate : q ∈ candidates p := (List.mem_flatMap.mp used).choose_spec.2
  have taken : [ban q].Sublist ((candidates p).map ban) := List.singleton_sublist.mpr (List.mem_map_of_mem candidate)
  have bound : (C [ban q]).length ≤ budget p := length_encList_sublist R taken
  unfold add
  split
  · omega
  · have h : (C (ban q :: f)).length ≤ (C f).length + (C [ban q]).length := by
      change ((encList R) (ban q :: f)).length ≤ ((encList R) f).length + ((encList R) [ban q]).length
      simp only [encList_cons,List.length_append]
      omega
    exact h.trans (Nat.add_le_add_left bound _)

theorem normalize_poly : ComputableInPolyTime normalize Q C := by
  have bound : PolyBounded (fun p : GuardManyChains.Instance => (Q p).length) budget :=
    ((map ban_poly).comp candidates_poly).polyBounded_length
  let payload := encPair B C
  have call := add_poly.comp ((fst payload A).snd'.prod (snd payload A))
  exact foldlWith_of_bounded_growth (step := fun (_ : Bool) => add) (const false)
    schedule_poly (fst C C) call bound grows_at_most

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) := LocalBinary.tryBinary_poly.comp normalize_poly

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
