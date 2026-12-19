import ResidualCofactorBlockCompile

/-! Native cost of finding blocks, including refusal, and building the projected network. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.Blocks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Trim (Query encQuery encNames)
open TernaryTable (Sample assignment)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encBlocks := encList encNames
private abbrev encSample := encList encNat
private abbrev encSampled := encPair encQuery encSample

theorem active_poly : ComputableInPolyTime active encQuery encNames :=
  filterWithInput (test := fun (q : Query) v => q.2.contains v)
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNames))
    (contains (fst encQuery encNat).snd' (snd encQuery encNat))

set_option maxHeartbeats 900000 in
theorem grow_poly : ComputableInPolyTime (fun p : Query × Names => grow p.1 p.2) (encPair encQuery encNames) encNames := by
  let ctx := encPair encQuery encNames
  let pair := fst ctx encNat
  let v := snd ctx encNat
  have neigh := (CNF.computableInPolyTime_distinctVars encNat).comp
    (TwoTerminal.localRows_poly.comp ((fst encQuery encNames).fst'.prod (snd encQuery encNames)))
  have test : ComputableInPolyTime (fun p : (Query × Names) × Nat =>
      p.1.2.contains p.2 || (TwoTerminal.localRows p.1.1.1 p.1.2).distinctVars.contains p.2)
      (encPair ctx encNat) encBool := bool_or' (contains pair.snd' v) (contains (neigh.comp pair) v)
  exact filterWithInput (test := fun (p : Query × Names) v =>
    p.2.contains v || (TwoTerminal.localRows p.1.1 p.2).distinctVars.contains v)
    (active_poly.comp (fst encQuery encNames)) test

private theorem reach_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × Nat => reach k p.1 p.2) (encPair encQuery encNat) encNames := by
  induction k with
  | zero => exact cons' (snd encQuery encNat) (const [])
  | succ k ih =>
    exact (grow_poly.comp' ((fst encQuery encNat).prod ih)).of_enc_eq
      (fun p => congrArg encNames (reach_succ k p.1 p.2))

private theorem offer_poly (k : Nat) : ComputableInPolyTime (fun p : Query × Nat => offer k p.1 p.2)
    (encPair encQuery encNat) encNames := by
  let p := fst (encPair encQuery encNat) encNat
  let v := snd (encPair encQuery encNat) encNat
  exact filterWithInput (test := fun (p : Query × Nat) v => (reach k p.1 p.2).contains v)
    (active_poly.comp (fst encQuery encNat)) (contains ((reach_poly k).comp p) v)

theorem blocks_poly (k : Nat) : ComputableInPolyTime (blocks k) encQuery encBlocks :=
  (AutarkyProfile.dedup_poly encNames).comp (mapWithInput active_poly (offer_poly k))

theorem ready_poly (k : Nat) : ComputableInPolyTime (ready k) encQuery encBool := by
  let ctx := encPair encQuery encNames
  let b := snd encQuery encNames
  let examined := fst ctx encNat
  have closed : ComputableInPolyTime (fun p : Query × Names => (grow p.1 p.2).all p.2.contains) ctx encBool :=
    allWithInput (test := fun (p : Query × Names) v => p.2.contains v) grow_poly
      (contains examined.snd' (snd ctx encNat))
  have small := unary_le' ((length_list encNat).comp b) (const k)
  exact allWithInput (test := blockCheck k) (blocks_poly k) (bool_and' small closed)

private theorem settled_poly : ComputableInPolyTime (fun p : (Names × Sample) × Clause Nat => settled p.1.1 p.1.2 p.2)
    (encPair (encPair encNames encSample) encRow) encBool := by
  let args := encPair encNames encSample
  let ctx := encPair args encRow
  let p := (fst ctx encLit).fst'
  let l := snd ctx encLit
  have guarded := contains p.fst' l.fst'
  have same := beq (contains p.snd' l.fst') l.snd'
  exact anyWithInput (test := fun (p : (Names × Sample) × Clause Nat) (l : Literal Nat) =>
    p.1.1.contains l.1 && (assignment p.1.2 l.1 == l.2)) (snd args encRow) (bool_and' guarded same)

set_option maxHeartbeats 900000 in
private theorem phase_poly : ComputableInPolyTime (fun p : Query × Sample => phase p.1 p.2) encSampled encCNF := by
  let c := fst encSampled encRow
  let r := snd encSampled encRow
  let q := fst encQuery encSample
  have fixed := settled_poly.comp ((c.fst'.snd'.prod c.snd').prod r)
  have rows := filterWithInput (test := fun (p : Query × Sample) r => !settled p.1.2 p.2 r)
    q.fst' (bool_not.comp fixed)
  exact mapWithInput (f := fun (p : Query × Sample) r => Trim.visible p.1.2 r) rows
    (Trim.visible_poly.comp (c.fst'.snd'.prod r))

private theorem factor_poly (k : Nat) : ComputableInPolyTime (factor k) encQuery encFactor :=
  (const ([] : CNF Nat)).prod (mapWithInput ((TernaryTable.samples_poly k).comp (snd encCNF encNames)) phase_poly)

theorem factor_phases (k : Nat) (q : Query) : (factor k q).2.length ≤ 2^k := by
  simpa [factor] using TernaryTable.samples_length k q.2

theorem network_poly (k : Nat) : ComputableInPolyTime (network k) encQuery encNetwork := by
  let q := fst encQuery encNames
  let b := snd encQuery encNames
  have rows := TwoTerminal.localRows_poly.comp (q.fst'.prod b)
  have parts := mapWithInput (f := fun (q : Query) b => factor k (TwoTerminal.localRows q.1 b,b))
    (blocks_poly k) ((factor_poly k).comp (rows.prod b))
  exact cons' (Trim.header_poly.prod (const ([[]] : List (CNF Nat)))) parts

theorem compile_poly (k : Nat) : ComputableInPolyTime (compile k) encQuery (encOption encNetwork) := by
  have reduce : ComputableInPolyTime prepare encQuery encQuery := Trim.prune_poly.prod (snd encCNF encNames)
  exact ((ready_poly k).ite ((optionSome encNetwork).comp (network_poly k)) (const none)).comp reduce

end CanonicalResidual.PhaseJoin.Cofactor.Blocks

#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.ready_poly
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.factor_phases
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.compile_poly
