import ResidualSemanticMinorityGuardSolver
import PvsNPNativeBridge

namespace CanonicalResidual.SemanticMinorityGuards

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedMinorityTail (eraseName renameLiteral sharedCNF)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encPairOfPivots := encPair encLit encLit
private abbrev encQuery := encPair encCNF encPairOfPivots
private abbrev encProfiles := encPair encCNF encCNF
private abbrev encDenial := encPair encCNF encRow

private theorem flip_poly : ComputableInPolyTime flip encLit encLit :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem deny_poly : ComputableInPolyTime deny encDenial encCNF := by
  have unit := cons' flip_poly (const ([] : Clause Nat))
  exact listAppend' ((ComputableInPolyTime.map unit).comp (snd encCNF encRow)) (fst encCNF encRow)

private theorem binary_poly : ComputableInPolyTime binary encCNF encBool := by
  have small := unary_le' (length_list encLit) (const 2)
  exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 2)) id'
    (small.comp (snd encCNF encRow))

set_option maxHeartbeats 750000 in
private theorem entails_poly : ComputableInPolyTime entails encProfiles encBool := by
  let q := fst encProfiles encRow
  let r := snd encProfiles encRow
  have query := deny_poly.comp (q.fst'.prod r)
  have noModel := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp query)
  unfold entails
  exact allWithInput (test := fun (p : ProfilePair) r => !(TwoSAT.solve (deny (p.1,r))))
    (snd encCNF encCNF) noModel

theorem equivalent_poly : ComputableInPolyTime equivalent encProfiles encBool := by
  let a := fst encCNF encCNF
  let b := snd encCNF encCNF
  have shapes := bool_and' (binary_poly.comp a) (binary_poly.comp b)
  exact bool_and' (bool_and' shapes entails_poly) (entails_poly.comp (b.prod a))

private theorem minority_poly : ComputableInPolyTime
    (fun p : Pivot × Clause Nat => minority p.1 p.2) (encPair encLit encRow) encBool :=
  contains (snd encLit encRow) (flip_poly.comp (fst encLit encRow))

private theorem erase_poly : ComputableInPolyTime
    (fun p : Nat × Clause Nat => eraseName p.1 p.2) (encPair encNat encRow) encRow := by
  let ctx := encPair encNat encRow
  let p := fst ctx encLit
  let l := snd ctx encLit
  exact filterWithInput (test := fun p l => l.1 != p.1) (snd encNat encRow)
    (bool_not.comp (beq l.fst' p.fst'))

private theorem profile_poly : ComputableInPolyTime
    (fun p : CNF Nat × Pivot => profile p.1 p.2) (encPair encCNF encLit) encCNF := by
  let ctx := encPair encCNF encLit
  let p := fst ctx encRow
  let r := snd ctx encRow
  have negative := minority_poly.comp (p.snd'.prod r)
  have rows := filterWithInput (test := fun (p : CNF Nat × Pivot) r => minority p.2 r)
    (fst encCNF encLit) negative
  exact mapWithInput (f := fun (p : CNF Nat × Pivot) r => eraseName p.2.1 r)
    rows (erase_poly.comp (p.snd'.fst'.prod r))

private theorem touches_poly : ComputableInPolyTime
    (fun p : Nat × Clause Nat => p.2.any fun l => l.1 == p.1) (encPair encNat encRow) encBool := by
  let ctx := encPair encNat encRow
  exact anyWithInput (test := fun p l => l.1 == p.1) (snd encNat encRow)
    (beq (snd ctx encLit).fst' (fst ctx encLit).fst')

private theorem sideCheck_poly : ComputableInPolyTime sideCheck encQuery encBool := by
  let p := fst encQuery encRow
  let r := snd encQuery encRow
  let v := p.snd'.fst'
  let w := p.snd'.snd'
  have negative := minority_poly.comp (v.prod r)
  have positive := contains r v
  have other := touches_poly.comp (w.fst'.prod r)
  exact allWithInput (test := fun (p : Query) r => !(minority p.2.1 r) ||
    (!(r.contains p.2.1) && !(r.any fun l => l.1 == p.2.2.1))) (fst encCNF encPairOfPivots)
    (bool_or' (bool_not.comp negative) (bool_and' (bool_not.comp positive) (bool_not.comp other)))

theorem admissible_poly : ComputableInPolyTime admissible encQuery encBool := by
  let f := fst encCNF encPairOfPivots
  let pair := snd encCNF encPairOfPivots
  let v := pair.fst'
  let w := pair.snd'
  have different := bool_not.comp (beq v.fst' w.fst')
  have reversed := sideCheck_poly.comp (f.prod (w.prod v))
  have semantic := equivalent_poly.comp
    ((profile_poly.comp (f.prod v)).prod (profile_poly.comp (f.prod w)))
  exact bool_and' (bool_and' (bool_and' different sideCheck_poly) reversed) semantic

private theorem pivots_poly : ComputableInPolyTime pivots encCNF (encList encLit) := by
  have lits := flatMapWithInput (f := fun (_ : CNF Nat) r => r) id' (snd encCNF encRow)
  change ComputableInPolyTime (fun f : CNF Nat => f.flatten.map flip) (encList encRow) (encList encLit)
  simpa only [Function.comp_def,List.flatMap_id'] using (ComputableInPolyTime.map flip_poly).comp lits

private theorem pairs_poly : ComputableInPolyTime pairs encCNF (encList encPairOfPivots) := by
  let ctx := encPair encCNF encLit
  have pairOf := ((fst ctx encLit).snd').prod (snd ctx encLit)
  have attach := mapWithInput (f := fun p w => (p.2,w)) (pivots_poly.comp (fst encCNF encLit)) pairOf
  exact flatMapWithInput (f := fun f v => (pivots f).map (fun w => (v,w))) pivots_poly attach

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encPairOfPivots) :=
  findWithInput (test := fun f p => admissible (f,p)) pairs_poly admissible_poly

private theorem trim_poly : ComputableInPolyTime
    (fun p : CNF Nat × Pivot => trim p.1 p.2) (encPair encCNF encLit) encCNF := by
  let ctx := encPair encCNF encLit
  have drop := minority_poly.comp ((fst ctx encRow).snd'.prod (snd ctx encRow))
  exact filterWithInput (test := fun (p : CNF Nat × Pivot) r => !(minority p.2 r))
    (fst encCNF encLit) (bool_not.comp drop)

private theorem rewrite_poly : ComputableInPolyTime
    (fun p : Pair × Pivot => renameLiteral (orientation p.1.1 p.1.2) p.1.1.1 p.2)
    (encPair encPairOfPivots encLit) encLit := by
  let v := (fst encPairOfPivots encLit).fst'
  let w := (fst encPairOfPivots encLit).snd'
  let l := snd encPairOfPivots encLit
  have left := v.fst'.prod (beq l.snd' v.snd')
  have right := v.fst'.prod (beq l.snd' w.snd')
  apply ((decide_eq' l.fst' v.fst').ite left ((decide_eq' l.fst' w.fst').ite right l)).of_enc_eq
  rintro ⟨⟨v,w⟩,l⟩
  change encLit (renameLiteral (orientation v w) v.1 l) =
    encLit (if decide (l.1 = v.1) = true then (v.1,l.2 == v.2)
      else if decide (l.1 = w.1) = true then (v.1,l.2 == w.2) else l)
  simp only [decide_eq_true_eq]
  by_cases x : l.1 = v.1
  · simp only [renameLiteral,orientation,ite_eq_left x,Option.elim_some]
  · simp only [renameLiteral,orientation,ite_eq_right x]
    split <;> rfl

set_option maxHeartbeats 750000 in
private theorem aliased_poly : ComputableInPolyTime
    (fun p : Query => aliased p.1 p.2.1 p.2.2) encQuery encCNF := by
  let inRow := encPair encQuery encRow
  let ctx := fst inRow encLit
  let l := snd inRow encLit
  have one := rewrite_poly.comp (ctx.fst'.snd'.prod l)
  have row := mapWithInput (f := fun (p : Query × Clause Nat) l =>
    renameLiteral (orientation p.1.2.1 p.1.2.2) p.1.2.1.1 l) (snd encQuery encRow) one
  have kept := trim_poly.comp ((fst encCNF encPairOfPivots).prod (snd encCNF encPairOfPivots).snd')
  exact mapWithInput (f := fun p r => r.map (renameLiteral (orientation p.2.1 p.2.2) p.2.1.1)) kept row

private theorem normalize_poly : ComputableInPolyTime normalize encCNF encCNF :=
  AutarkyProfile.uniqueRows_poly.comp (ComputableInPolyTime.map (AutarkyProfile.dedup_poly encLit))

set_option maxHeartbeats 750000 in
theorem squeeze_poly : ComputableInPolyTime squeeze encCNF encCNF := by
  unfold squeeze
  exact optionElimWithInput (body := fun (f : CNF Nat) p => normalize (aliased f p.1 p.2)) pick_poly id'
    (normalize_poly.comp aliased_poly)

theorem finish_poly : ComputableInPolyTime finish encCNF encCNF :=
  SharedMinorityTail.iteratePoly_of_shape (length_list encRow) squeeze_poly
    (fun f => (squeeze_shape f).1) (fun f => (squeeze_shape f).2.1) (fun f => (squeeze_shape f).2.2)

theorem finish_width (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ finish f, r.length ≤ 3 := by
  unfold finish
  generalize f.length = n
  induction n with
  | zero => exact width
  | succ n ih => rw [Function.iterate_succ_apply']; exact (squeeze_shape _).2.1 3 ih

theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, (∀ r ∈ f, r.length ≤ 3) → pick f = none → (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let fits (f : CNF Nat) := f.all (fun r => decide (r.length ≤ 3))
  have widthTest (f : CNF Nat) : fits f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp only [fits,List.all_eq_true,decide_eq_true_eq]
  have test : ComputableInPolyTime fits encCNF encBool :=
    allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3)) id'
      ((unary_le' (length_list encLit) (const 3)).comp (snd encCNF encRow))
  let run (f : CNF Nat) := if fits f then ask (finish f) else false
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider run (test.ite (native.comp finish_poly) (const false)) _ enc
  intro f
  change run f = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  rw [← widthTest]
  by_cases yes : fits f = true
  · simpa [run,yes] using
      (correct _ (finish_width f ((widthTest f).mp yes)) (finish_fixed f)).trans (finish_sat f)
  · simp [run,yes]

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) := by
  have old := SharedMinorityTail.solveAfterShare_poly
  exact optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (old.comp finish_poly) old
    ((optionSome encBool).comp (snd encCNF encBool))

def matched : CNF Nat :=
  [[(0,false),(1,true)],[(3,false),(1,true),(2,true)],[(3,false),(1,true),(2,false)],
   [(0,true),(3,true),(1,false)],[(0,true),(3,true),(2,true)],[(0,true),(3,true),(2,false)]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem matched_decided : profile matched (0,true) = [[(1,true)]] ∧
    profile matched (3,true) = [[(1,true),(2,true)],[(1,true),(2,false)]] ∧
    SharedMinorityTail.pickTail matched = none ∧ SharedMinorityTail.solveAfterShare matched = none ∧
    pick matched = some ((0,true),(3,true)) ∧
    squeeze matched = [[(0,false),(1,true)],[(0,true),(1,false)],[(0,true),(2,true)],[(0,true),(2,false)]] ∧
    solve matched = some true := by decide

def mismatched : CNF Nat :=
  [[(0,false),(1,true)],[(3,false),(1,true),(2,true)],[(3,true)],[(1,false)],[(2,true)]]

theorem mismatched_rejected : admissible (mismatched,(0,true),(3,true)) = false ∧ mismatched.Satisfiable ∧
    ¬ (aliased mismatched (0,true) (3,true)).Satisfiable := by
  refine ⟨by decide,⟨fun v => v = 2 || v = 3,by decide⟩,?_⟩
  intro sat
  have yes := (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨by decide,sat⟩)
  have no : TwoSAT.solve (aliased mismatched (0,true) (3,true)) = false := by decide
  simp [no] at yes

open ParityElimination.WidthTwo.IsolatedTriangles (capEscape)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem capEscape_still_fixed : pick capEscape = none ∧ solve capEscape = none := by decide

end CanonicalResidual.SemanticMinorityGuards

#print axioms CanonicalResidual.SemanticMinorityGuards.pick_valid
#print axioms CanonicalResidual.SemanticMinorityGuards.pick_none_iff
#print axioms CanonicalResidual.SemanticMinorityGuards.squeeze_strict
#print axioms CanonicalResidual.SemanticMinorityGuards.finish_fixed
#print axioms CanonicalResidual.SemanticMinorityGuards.P_eq_NP_of_fixed_solver
#print axioms CanonicalResidual.SemanticMinorityGuards.solve_exact
#print axioms CanonicalResidual.SemanticMinorityGuards.solve_preserves_success
#print axioms CanonicalResidual.SemanticMinorityGuards.solve_poly
#print axioms CanonicalResidual.SemanticMinorityGuards.matched_decided
#print axioms CanonicalResidual.SemanticMinorityGuards.mismatched_rejected
#print axioms CanonicalResidual.SemanticMinorityGuards.capEscape_still_fixed
