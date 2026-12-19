import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedAdjacentCycle

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.AdjacentCycle

open SignedSharing (Form Triple Source encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1600000

private def exteriorName (x : Nat) : Bool := Decidable.decide (x ≤ 1) || Decidable.decide (7 ≤ x)

private theorem exteriorName_exact (x : Nat) : exteriorName x = true ↔ x < 2 ∨ 7 ≤ x := by
  simp only [exteriorName,Bool.or_eq_true,decide_eq_true_eq]
  omega

private def exteriorRow (r : Triple) : Bool :=
  exteriorName r.1 && exteriorName r.2.1 && exteriorName r.2.2

private def exteriorClause (r : Cslib.Logic.PL.Clause Nat) : Bool := r.all fun lit => exteriorName lit.1

def cut (s : State) : Nat := s.2.length - 7

def admitsTail (s : State) : Bool :=
  Decidable.decide (s.2.drop (cut s) = Pivot.cycle) &&
    (s.2.take (cut s)).all exteriorRow && s.1.all exteriorClause

def trimTail (s : State) : State :=
  if admitsTail s then (s.1,s.2.take (cut s)) else s

theorem admits_tail_exact (s : State) :
    admitsTail s = true ↔ s.2.drop (cut s) = Pivot.cycle ∧
      (∀ v ∈ Pivot.names (s.2.take (cut s)),v < 2 ∨ 7 ≤ v) ∧
      (∀ v ∈ s.1.vars,v < 2 ∨ 7 ≤ v) := by
  simp only [admitsTail,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  refine and_congr_right (fun _ => and_congr ?_ ?_)
  · constructor
    · intro checked v hv
      obtain ⟨r,used,hit⟩ := List.mem_flatMap.mp hv
      have good := List.all_eq_true.mp checked r used
      simp only [exteriorRow,Bool.and_eq_true,exteriorName_exact] at good
      simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact good.1.1
      · exact good.1.2
      · exact good.2
    · intro safe
      apply List.all_eq_true.mpr
      intro r used
      have safeAt (v) (hit : v ∈ Pivot.rowNames r) := safe v (List.mem_flatMap.mpr ⟨r,used,hit⟩)
      simp only [exteriorRow,Bool.and_eq_true,exteriorName_exact]
      exact ⟨⟨safeAt _ (by simp [Pivot.rowNames]),safeAt _ (by simp [Pivot.rowNames])⟩,
        safeAt _ (by simp [Pivot.rowNames])⟩
  · constructor
    · intro checked v used
      obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
      have clause := List.all_eq_true.mp checked r hr
      exact (exteriorName_exact v).mp (List.all_eq_true.mp clause (v,b) hb)
    · intro safe
      apply List.all_eq_true.mpr
      intro r used
      apply List.all_eq_true.mpr
      intro lit seen
      exact (exteriorName_exact _).mpr (safe _ (CNF.mem_vars.mpr ⟨r,used,lit.2,seen⟩))

theorem trim_tail_sat (s : State) : Sat (trimTail s) ↔ Sat s := by
  cases h : admitsTail s with
  | false => simp [trimTail,h]
  | true =>
    obtain ⟨tail,outer,base⟩ := (admits_tail_exact s).mp h
    have recombine := List.take_append_drop (cut s) s.2
    rw [tail] at recombine
    have rebuild : (s.1,s.2.take (cut s) ++ Pivot.cycle) = s := by
      rw [recombine]
    rw [trimTail,ite_eq_left h]
    constructor
    · rintro ⟨a,source⟩
      obtain ⟨b,_,yes⟩ := (private_cycle_exact base outer a).mp source
      exact ⟨b,by rw [← rebuild]; exact yes⟩
    · rintro ⟨b,source⟩
      rw [←rebuild] at source
      exact ⟨b,(private_cycle_exact base outer b).mpr ⟨b,fun _ _ => rfl,source⟩⟩

def sharedNegative : State := ((framed true false).1 ++ [[(2,true)]],Pivot.cycle)

theorem private_trimmed : trimTail (framed true false) = ((framed true false).1,[]) := by
  decide +kernel

theorem shared_kept : trimTail sharedNegative = sharedNegative := by
  decide +kernel

theorem sharedNegative_unsat : ¬ Sat sharedNegative := by
  rintro ⟨a,board,body⟩
  change ((framed true false).1 ++ [[(2,true)]]).eval a = true at board
  rw [CNF.eval_append,Bool.and_eq_true,framed_eval] at board
  have two : a 2 = true := by
    simpa [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] using board.2
  have row := body (1,0,2) (by decide : (1,0,2) ∈ Pivot.cycle)
  change a 1 = a 0 ∨ a 1 = a 2 at row
  simp [board.1.1,board.1.2,two] at row

theorem shared_removal_changes_answer : Sat (sharedNegative.1,[]) ∧ ¬ Sat sharedNegative := by
  refine ⟨⟨fun x => x != 1,?_,by simp [Source]⟩,sharedNegative_unsat⟩
  change ((framed true false).1 ++ [[(2,true)]]).eval (fun x => x != 1) = true
  rw [CNF.eval_append,Bool.and_eq_true,framed_eval]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev T := encTriple
private abbrev S := encPair C encForm

private theorem exteriorName_poly : ComputableInPolyTime exteriorName N B :=
  bool_or.comp ((binary_le' id' (const 1)).prod (binary_le' (const 7) id'))

private theorem exteriorRow_poly : ComputableInPolyTime exteriorRow T B := by
  let pair := snd N (encPair N N)
  let x := exteriorName_poly.comp (fst N (encPair N N))
  let y := exteriorName_poly.comp pair.fst'
  let z := exteriorName_poly.comp pair.snd'
  exact bool_and.comp ((bool_and.comp (x.prod y)).prod z)

private theorem exteriorClause_poly : ComputableInPolyTime exteriorClause R B :=
  allWithInput (test := fun (_ : Cslib.Logic.PL.Clause Nat) (l : Literal Nat) => exteriorName l.1)
    id' (exteriorName_poly.comp (snd R L).fst')

theorem admits_tail_poly : ComputableInPolyTime admitsTail S B := by
  let raw := snd C encForm
  let n := unary_sub' ((length_list T).comp raw) (const 7)
  let rest := listTakeWithInput raw n
  let tail := listDropWithInput raw n
  let same := decide_eq' tail (const Pivot.cycle)
  let noOuter := allWithInput (test := fun (_ : State) r => exteriorRow r) rest
    (exteriorRow_poly.comp (snd S T))
  let noBoard := allWithInput (test := fun (_ : State) r => exteriorClause r) (fst C encForm)
    (exteriorClause_poly.comp (snd S R))
  exact bool_and.comp ((bool_and.comp (same.prod noOuter)).prod noBoard)

theorem trim_tail_poly : ComputableInPolyTime trimTail S S := by
  let raw := snd C encForm
  let n := unary_sub' ((length_list T).comp raw) (const 7)
  exact admits_tail_poly.ite ((fst C encForm).prod (listTakeWithInput raw n)) id'

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.AdjacentCycle
