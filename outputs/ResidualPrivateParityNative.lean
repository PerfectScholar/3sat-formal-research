import ResidualPrivateParitySize
import ResidualAffineDisjointCoverNative

namespace CanonicalResidual.PhaseJoin.PrivateParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)
open AffineDenialFusion (Query encQuery)

set_option maxHeartbeats 1000000

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encGuard := encPair encLit encRow
private abbrev encGuards := encList encGuard
private abbrev encCandidate := encPair encQuery encEqn
private abbrev encClauseInfo := encPair encNames encRow
private abbrev encCNFInfo := encPair encNames encCNF
private abbrev encLookup := encPair encGuards encNat

private theorem inside_poly : ComputableInPolyTime inside (encPair encNames encLit) encBool :=
  contains (fst encNames encLit) (snd encNames encLit).fst'

private theorem hidden_poly : ComputableInPolyTime hidden encClauseInfo encRow := by
  let p := fst encClauseInfo encLit
  let l := snd encClauseInfo encLit
  exact filterWithInput (test := fun (p : List Nat × Clause Nat) l => inside (p.1,l))
    (snd encNames encRow) (inside_poly.comp (p.fst'.prod l))

private theorem body_poly : ComputableInPolyTime body encClauseInfo encRow := by
  let p := fst encClauseInfo encLit
  let l := snd encClauseInfo encLit
  exact filterWithInput (test := fun (p : List Nat × Clause Nat) l => !inside (p.1,l))
    (snd encNames encRow) (bool_not.comp (inside_poly.comp (p.fst'.prod l)))

private theorem outside_poly : ComputableInPolyTime outside encClauseInfo encBool := by
  have empty : ComputableInPolyTime (List.isEmpty : Clause Nat → Bool) encRow encBool := by fun_prop
  exact empty.comp hidden_poly

private theorem entry_poly : ComputableInPolyTime entry encClauseInfo encGuard :=
  ((headD (encA := encLit) (encL := encRow) (0,false)).comp hidden_poly).prod body_poly

private theorem exterior_poly : ComputableInPolyTime exterior encCNFInfo encCNF := by
  let p := fst encCNFInfo encRow
  let c := snd encCNFInfo encRow
  exact filterWithInput (test := fun (p : List Nat × CNF Nat) c => outside (p.1,c))
    (snd encNames encCNF) (outside_poly.comp (p.fst'.prod c))

private theorem guards_poly : ComputableInPolyTime guards encCNFInfo encGuards := by
  let p := fst encCNFInfo encRow
  let c := snd encCNFInfo encRow
  let arc := p.fst'.prod c
  have watched := filterWithInput (test := fun (p : List Nat × CNF Nat) c => !outside (p.1,c))
    (snd encNames encCNF) (bool_not.comp (outside_poly.comp arc))
  exact mapWithInput (f := fun (p : List Nat × CNF Nat) c => entry (p.1,c)) watched (entry_poly.comp arc)

private theorem lookup_poly : ComputableInPolyTime lookup encLookup (encOption encGuard) := by
  let p := fst encLookup encGuard
  let g := snd encLookup encGuard
  exact findWithInput (test := fun (p : Guards × Nat) g => decide (g.1.1 = p.2))
    (fst encGuards encNat) (decide_eq' g.fst'.fst' p.snd')

private theorem idle_poly : ComputableInPolyTime idle encLookup encBool := by
  have hint := optionMapWithInput (f := fun (_ : Guards × Nat) (g : Guard) => g.1.2)
    lookup_poly (snd encLookup encGuard).fst'.snd'
  exact optionGetDWithInput hint (const false)

private theorem rest_poly : ComputableInPolyTime rest (encPair encSystem encEqn) encSystem := by
  let arg := encPair encSystem encEqn
  let p := fst arg encEqn
  let e := snd arg encEqn
  have neq : ComputableInPolyTime (fun p : (Equations × Eqn) × Eqn => decide (p.2 ≠ p.1.2))
      (encPair arg encEqn) encBool := (bool_not.comp (decide_eq' e p.snd')).of_enc_eq (fun _ => by simp)
  exact filterWithInput (test := fun (p : Equations × Eqn) e => decide (e ≠ p.2)) (fst encSystem encEqn) neq

private theorem distinct_poly : ComputableInPolyTime distinct encNames encBool := by
  let size := length_list encNat
  exact decide_eq' (size.comp (AutarkyProfile.dedup_poly encNat)) size

private theorem scopeRow_poly : ComputableInPolyTime (fun p : List Nat × Eqn => p.2.vars.all fun v => !(p.1.contains v))
    (encPair encNames encEqn) encBool := by
  let arg := encPair encNames encEqn
  let s := fst arg encNat
  let v := snd arg encNat
  have vars := encAffineEquation_vars_polyTime encNat (snd encNames encEqn)
  exact allWithInput (test := fun (p : List Nat × Eqn) v => !(p.1.contains v)) vars
    (bool_not.comp (contains s.fst' v))

private theorem scope_poly : ComputableInPolyTime
    (fun p : Candidate => (rest (p.1.1,p.2)).all fun e => e.vars.all fun v => !(p.2.vars.contains v))
    encCandidate encBool := by
  let q := fst encQuery encEqn
  let e := snd encQuery encEqn
  let p := fst encCandidate encEqn
  let other := snd encCandidate encEqn
  have vars := encAffineEquation_vars_polyTime encNat p.snd'
  exact allWithInput (test := fun (p : Candidate) e => e.vars.all fun v => !(p.2.vars.contains v))
    (rest_poly.comp (q.fst'.prod e)) (scopeRow_poly.comp (vars.prod other))

private theorem deterministic_poly : ComputableInPolyTime
    (fun gs : Guards => gs.all fun g => decide (lookup (gs,g.1.1) = some g)) encGuards encBool := by
  let p := fst encGuards encGuard
  let g := snd encGuards encGuard
  have answer := lookup_poly.comp (p.prod g.fst'.fst')
  exact allWithInput (test := fun (p : Guards) g => decide (lookup (p,g.1.1) = some g)) id'
    (decide_eq' answer ((optionSome encGuard).comp g))

attribute [local irreducible] hidden body guards lookup idle

private theorem check_poly : ComputableInPolyTime check encCandidate encBool := by
  let q := fst encQuery encEqn
  let e := snd encQuery encEqn
  let ns := encAffineEquation_vars_polyTime encNat e
  let p := fst encCandidate encRow
  let c := snd encCandidate encRow
  have names := encAffineEquation_vars_polyTime encNat p.snd'
  have count := (length_list encLit).comp (hidden_poly.comp (names.prod c))
  have legal := allWithInput (test := fun (p : Candidate) c => decide ((hidden (p.2.vars,c)).length ≤ 1))
    q.snd' (unary_le' count (const 1))
  have ds := deterministic_poly.comp (guards_poly.comp (ns.prod q.snd'))
  exact bool_and' (bool_and' (bool_and' (bool_and' (contains q.fst' e) (distinct_poly.comp ns)) scope_poly) legal) ds

private abbrev encParityInput := encPair encNames encGuards

private theorem idleParity_poly : ComputableInPolyTime idleParity encParityInput encBool := by
  let p := fst encParityInput encNat
  let v := snd encParityInput encNat
  have bits := mapToBitsWithInput (f := fun (p : List Nat × Guards) v => idle (p.2,v))
    (fst encNames encGuards) (idle_poly.comp (p.snd'.prod v))
  exact XORSAT.computableInPolyTime_sum.comp bits

private theorem hasFree_poly : ComputableInPolyTime hasFree encParityInput encBool := by
  let p := fst encParityInput encNat
  let v := snd encParityInput encNat
  have hit := lookup_poly.comp (p.snd'.prod v)
  have none : ComputableInPolyTime (Option.isNone : Option Guard → Bool) (encOption encGuard) encBool :=
    (bool_not.comp (optionIsSome (id' (encIn := encOption encGuard)))).of_enc_eq (fun x => by cases x <;> rfl)
  exact anyWithInput (test := fun (p : List Nat × Guards) v => (lookup (p.2,v)).isNone)
    (fst encNames encGuards) (none.comp hit)

private theorem combined_poly : ComputableInPolyTime combined encGuards encRow := by
  have flatten := flatMapWithInput (f := fun (_ : Guards) (g : Guard) => g.2) id'
    (snd encGuards encGuard).snd'
  exact (AutarkyProfile.dedup_poly encLit).comp flatten

private theorem extra_poly : ComputableInPolyTime (fun p : Eqn × Guards => extra p.1 p.2)
    (encPair encEqn encGuards) encCNF := by
  let e := fst encEqn encGuards
  let gs := snd encEqn encGuards
  let input := (encAffineEquation_vars_polyTime encNat e).prod gs
  have same := decide_eq' (idleParity_poly.comp input) (encAffineEquation_rhs_polyTime encNat e)
  have free := hasFree_poly.comp input
  let nil := const (encIn := encPair encEqn encGuards) (encOut := encCNF) ([] : CNF Nat)
  exact (bool_or' same free).ite nil (cons' (combined_poly.comp gs) nil)

private theorem projectRow_poly : ComputableInPolyTime projectRow encCandidate encQuery := by
  let q := fst encQuery encEqn
  let e := snd encQuery encEqn
  let ns := encAffineEquation_vars_polyTime encNat e
  let ctx := ns.prod q.snd'
  have append := listAppend' (exterior_poly.comp ctx) (extra_poly.comp (e.prod (guards_poly.comp ctx)))
  exact (rest_poly.comp (q.fst'.prod e)).prod append

private theorem eligible_poly : ComputableInPolyTime eligible encQuery (encOption encEqn) :=
  findWithInput (test := fun (q : Query) e => check (q,e)) (fst encSystem encCNF) check_poly

private theorem step_poly : ComputableInPolyTime step encQuery encQuery :=
  optionElimWithInput (body := fun (q : Query) e => projectRow (q,e)) eligible_poly id' projectRow_poly

theorem close_poly : ComputableInPolyTime close encQuery encQuery := by
  let count := (length_list encEqn).comp (fst encSystem encCNF)
  have cap : PolyBounded (fun q : Query => (encQuery q).length) (fun q => 2*(encQuery q).length) :=
    (PolyBounded.const 2).mul PolyBounded.self
  exact iterateWith (par := id) (step := fun (_ : Query) => step) id' count id'
    (step_poly.comp (snd encQuery encQuery)) cap iterate_bound

private theorem invisible_poly : ComputableInPolyTime invisible encQuery encNames := by
  let p := fst encQuery encNat
  let v := snd encQuery encNat
  have read := (CNF.computableInPolyTime_distinctVars encNat).comp p.snd'
  exact filterWithInput (test := fun (q : Query) v => !q.2.distinctVars.contains v)
    (AffineRows.labels_poly.comp (fst encSystem encCNF)) (bool_not.comp (contains read v))

theorem collapse_poly : ComputableInPolyTime collapse encQuery encQuery :=
  (AffineRows.project_poly.comp ((fst encSystem encCNF).prod invisible_poly)).prod (snd encSystem encCNF)

theorem reduce_poly : ComputableInPolyTime reduce encQuery encQuery := close_poly.comp collapse_poly

theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) := AffineClauseVolume.solve_poly.comp reduce_poly

end CanonicalResidual.PhaseJoin.PrivateParity

#print axioms CanonicalResidual.PhaseJoin.PrivateParity.reduce_poly
#print axioms CanonicalResidual.PhaseJoin.PrivateParity.solve_poly
