import ResidualHornBlock
import ResidualCofactorTrim

namespace CanonicalResidual.PhaseJoin.Cofactor.HornBlock

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample assignment)

abbrev encNames := encList encNat
abbrev encQuery := encPair encCNF encNames
abbrev encPoint := encPair encQuery encNames
private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

private theorem localClause_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => localClause p.1 p.2)
    (encPair encNames encRow) encRow :=
  filterWithInput (snd encNames encRow) (contains (fst (encPair encNames encRow) encLit).fst'
    (snd (encPair encNames encRow) encLit).fst')

private theorem visibleTrue_poly :
    ComputableInPolyTime (fun p : (List Nat × Sample) × Clause Nat => visibleTrue p.1.1 (assignment p.1.2) p.2)
      (encPair (encPair encNames encNames) encRow) encBool := by
  let pair := encPair encNames encNames
  let arg := encPair pair encRow
  let ctx := (fst arg encLit).fst'
  let lit := snd arg encLit
  have value : ComputableInPolyTime (fun p : ((List Nat × Sample) × Clause Nat) × Literal Nat =>
      p.2.eval (assignment p.1.1.2)) (encPair arg encLit) encBool :=
    Literal.computableInPolyTime_eval lit
      (contains ((fst (encPair arg encLit) encNat).fst'.fst').snd' (snd (encPair arg encLit) encNat))
  exact anyWithInput (snd pair encRow) (bool_and' (bool_not.comp (contains ctx.fst' lit.fst')) value)

private theorem hornCheck_poly : ComputableInPolyTime hornCheck encCNF encBool := by
  unfold hornCheck
  fun_prop

theorem residual_poly : ComputableInPolyTime (fun p : Query × Sample => residual p.1 (assignment p.2))
    encPoint encCNF := by
  let q := fst encQuery encNames
  let row := snd encPoint encRow
  let ctx := fst encPoint encRow
  have test := visibleTrue_poly.comp ((ctx.fst'.snd'.prod ctx.snd').prod row)
  have keep := filterWithInput (test := fun (p : Query × Sample) c => !visibleTrue p.1.2 (assignment p.2) c)
    q.fst' (bool_not.comp test)
  exact mapWithInput keep (localClause_poly.comp (ctx.fst'.snd'.prod row))

theorem ready_poly : ComputableInPolyTime ready encQuery encBool := by
  let args := fst encQuery encRow
  have fs := mapWithInput (f := fun (q : Query) c => localClause q.2 c) (fst encCNF encNames)
    (localClause_poly.comp (args.snd'.prod (snd encQuery encRow)))
  exact hornCheck_poly.comp fs

theorem evaluate_poly : ComputableInPolyTime evaluate encPoint (encOption encBool) :=
  (hornCheck_poly.comp residual_poly).ite
    ((optionSome encBool).comp (HornSAT.computableInPolyTime_solve.comp residual_poly)) (const none)

def witnessSample (p : Query × Sample) : Sample :=
  let r := residual p.1 (assignment p.2)
  (p.2.filter fun v => !p.1.2.contains v) ++ HornSAT.forced r (r.numVars + 1)

theorem witnessSample_exact (q : Query) (xs : Sample) : assignment (witnessSample (q,xs)) = witness q (assignment xs) := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [witnessSample,assignment,List.contains_iff_mem,List.mem_append,List.mem_filter,witness,assemble]
  by_cases here : v ∈ q.2
  · simp [here,HornSAT.assignment]
  · have absent : v ∉ HornSAT.forced (residual q (assignment xs)) ((residual q (assignment xs)).numVars + 1) :=
      fun seen => here (residual_scope ((HornSAT.forced_sublist _ _).subset seen))
    simp [here,absent]

theorem witnessSample_poly : ComputableInPolyTime witnessSample encPoint encNames := by
  let ctx := fst encPoint encNat
  have visible := filterWithInput (test := fun (p : Query × Sample) v => !p.1.2.contains v)
    (snd encQuery encNames) (bool_not.comp (contains ctx.fst'.snd' (snd encPoint encNat)))
  exact listAppend' visible (HornSAT.computableInPolyTime_forced.comp residual_poly)

private theorem local_map_size (hs : List Nat) (f : CNF Nat) :
    (encCNF (f.map (localClause hs))).length ≤ (encCNF f).length := by
  induction f with
  | nil => rfl
  | cons c rest ih =>
    have rowSize : (encRow (localClause hs c)).length ≤ (encRow c).length :=
      length_encList_sublist encLit List.filter_sublist
    change ((encList encRow) ((localClause hs c)::rest.map (localClause hs))).length ≤
      ((encList encRow) (c::rest)).length
    change ((encList encRow) (rest.map (localClause hs))).length ≤ ((encList encRow) rest).length at ih
    simp only [encList_cons,List.length_append,length_frame]
    omega

theorem residual_size (q : Query) (a : Assignment) : (encCNF (residual q a)).length ≤ (encCNF q.1).length :=
  (local_map_size q.2 _).trans (length_encList_sublist encRow List.filter_sublist)

def visibleNames (q : Query) : List Nat := q.1.distinctVars.filter fun v => !q.2.contains v

theorem visibleNames_mem {q : Query} {v : Nat} : v ∈ visibleNames q ↔ v ∈ q.1.vars ∧ v ∉ q.2 := by
  simp [visibleNames,CNF.mem_distinctVars]

theorem visibleNames_nodup (q : Query) : (visibleNames q).Nodup :=
  (CNF.nodup_distinctVars q.1).filter _

theorem visibleNames_poly : ComputableInPolyTime visibleNames encQuery encNames := by
  let q := fst encQuery encNat
  exact filterWithInput (test := fun (p : Query) v => !p.2.contains v)
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNames))
    (bool_not.comp (contains q.snd' (snd encQuery encNat)))

end CanonicalResidual.PhaseJoin.Cofactor.HornBlock

#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.residual_size
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.ready_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.evaluate_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.witnessSample_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.HornBlock.witnessSample_poly
