import ResidualColourPaletteBoundaryGateWitnessPairDemandsSolver
import ResidualColourPaletteBoundaryGateWitnessSemanticRootsNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows precedes precedes_poly)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev F := encPair C (encPair O C)
private abbrev ScopeCode := encPair encRows C
private abbrev Raw := encPair B (encPair ScopeCode R)
private abbrev Result := encOption B
private abbrev I := encPair O R
private abbrev P := encPair I L
private abbrev V := encPair I R
private abbrev J := encPair O Zs
private abbrev W := encPair J Z
private abbrev E := encPair (encPair (encPair O N) Zs) Z
private abbrev S := encPair C Zs
private abbrev Q := encPair S Z

theorem permits_poly : ComputableInPolyTime permits P B := by
  let q := fst P L
  have check := precedes_poly.comp (q.fst'.fst'.prod (q.snd'.prod (snd P L)))
  exact allWithInput (test := fun (p : (Oracle × Clause Nat) × Lit) (q : Lit) =>
      !precedes p.1.1 p.2 q)
    (fst I L).snd' (bool_not.comp check)

theorem options_poly : ComputableInPolyTime options V R := by
  let test := permits_poly.comp ((fst V L).fst'.prod (snd V L))
  exact filterWithInput (test := fun (p : (Oracle × Clause Nat) × Clause Nat) (l : Lit) => permits (p.1,l))
    (snd I R) test

private theorem implication_poly : ComputableInPolyTime implication (encPair N (encPair N N)) R := by
  let left := (fst N (encPair N N)).prod (const (encOut := B) false)
  let mid := (snd N (encPair N N)).fst'.prod (const (encOut := B) false)
  let right := (snd N (encPair N N)).snd'.prod (const (encOut := B) true)
  exact cons' left (cons' mid (cons' right (const [])))

theorem emit_poly : ComputableInPolyTime emit E C := by
  let p := fst E Z
  let u := p.snd'
  let v := snd E Z
  let env := p.fst'.fst'
  have clash := PairTest.incompatible_poly.comp (env.fst'.prod (u.fst'.prod v.fst'))
  have checked := filterWithInput (test := fun (q : ((Oracle × Nat) × Indexed) × Row) (t : Row) =>
    PairTest.incompatible (q.1.1.1,q.2.1,t.1)) (fst (encPair (encPair O N) Zs) Z).snd' clash
  exact mapWithInput (f := fun (q : ((Oracle × Nat) × Indexed) × Row) (t : Row) =>
    implication (q.2.2,t.2,q.1.1.2)) checked (implication_poly.comp (u.snd'.prod (v.snd'.prod env.snd')))

private theorem filtered_poly : ComputableInPolyTime
    (fun q : (Oracle × Indexed) × Row => q.1.2.map fun u => (options ((q.1.1,q.2.1),u.1),u.2)) W Zs := by
  let p := fst W Z
  let u := snd W Z
  have reduced := options_poly.comp ((p.fst'.fst'.prod p.snd'.fst').prod u.fst')
  exact mapWithInput (f := fun (q : (Oracle × Indexed) × Row) (v : Row) =>
    (options ((q.1.1,q.2.1),v.1),v.2)) (fst J Z).snd' (reduced.prod u.snd')

attribute [local irreducible] emit options

theorem rulesFor_poly : ComputableInPolyTime rulesFor W C := by
  let saved := encPair W Zs
  let p := fst saved Z
  let w := p.fst'
  let pair := w.fst'.fst'.prod w.snd'.snd'
  have clause := emit_poly.comp ((pair.prod p.snd').prod (snd saved Z))
  have output := flatMapWithInput (f := fun (q : ((Oracle × Indexed) × Row) × Indexed) (u : Row) =>
    emit (((q.1.1.1,q.1.2.2),q.2),u)) (snd W Zs) clause
  exact output.comp (id'.prod filtered_poly)

theorem rules_poly : ComputableInPolyTime rules J C :=
  flatMapWithInput (f := fun (p : Oracle × Indexed) (w : Row) => rulesFor (p,w)) (snd O Zs) rulesFor_poly

theorem off_poly : ComputableInPolyTime off (encPair Zs N) Zs := by
  let arg := encPair Zs N
  let same := beq (snd arg Z).snd' (fst arg Z).snd'
  exact filterWithInput (test := fun (p : Indexed × Nat) (u : Row) => u.2 != p.2) (fst Zs N) (bool_not.comp same)

private theorem demands_poly : ComputableInPolyTime demands Zs C :=
  map (cons' ((snd R N).prod (const (encOut := B) true)) (const []))

theorem denial_poly : ComputableInPolyTime denial Q C := by
  let v := (snd S Z).snd'
  have kept := off_poly.comp ((fst S Z).snd'.prod v)
  have offValue := v.prod (const (encOut := B) false)
  have unit := cons' offValue (const ([] : Clause Nat))
  exact listAppend' (listAppend' (fst S Z).fst' (demands_poly.comp kept)) (cons' unit (const []))

theorem droppable_poly : ComputableInPolyTime droppable Q B :=
  bool_not.comp (HornSAT.computableInPolyTime_solve.comp denial_poly)

attribute [local irreducible] droppable off

theorem trimOne_poly : ComputableInPolyTime trimOne Q Zs := by
  let remain := (fst S Z).snd'
  exact droppable_poly.ite (off_poly.comp (remain.prod (snd S Z).snd')) remain

theorem trim_poly : ComputableInPolyTime trim S Zs := by
  exact (foldlWith_spec (step := fun db keep r => trimOne ((db,keep),r))
    (fst C Zs) (snd C Zs) (snd C Zs) trimOne_poly
    (fun test _ keep => keep.Sublist test.2) (fun _ => List.Sublist.refl _)
    (fun _ _ keep r _ inv => (trimOne_sublist _).trans inv)
    (size := fun p => (S p).length) PolyBounded.self
    (fun test _ keep _ inv => by
      have shorter : (Zs keep).length ≤ (Zs test.2).length := length_encList_sublist Z inv
      change (Zs keep).length ≤ (encPair C Zs test).length
      rw [length_encPair]
      omega)).1

private theorem index_poly : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs := by
  have row : ComputableInPolyTime (id (α := Row)) (encPair R U) Z :=
    ((fst R U).prod (unary_to_binary.comp (snd R U))).of_enc_eq (fun _ => rfl)
  exact ((map row).comp (zipIdx R)).of_enc_eq (fun _ => by simp)

attribute [local irreducible] rules trim

theorem prune_poly : ComputableInPolyTime prune F F := by
  let p := fst F Zs
  let rs := snd F Zs
  let o := p.snd'.fst'
  let db := rules_poly.comp (o.prod rs)
  have out := ((map (fst R N)).comp (trim_poly.comp (db.prod rs)))
  exact (p.fst'.prod (o.prod out)).comp (id'.prod (index_poly.comp (snd C (encPair O C)).snd'))

theorem prepare_poly : ComputableInPolyTime prepare ScopeCode F :=
  prune_poly.comp Semantic.prepare_poly

private theorem combined : ComputableInPolyTime (fun q : Prepared => q.1 ++ q.2.2) F C :=
  listAppend' (fst C (encPair O C)) (snd C (encPair O C)).snd'

theorem foldedScope_poly : ComputableInPolyTime foldedScope ScopeCode C :=
  combined.comp prepare_poly

theorem solve_poly : ComputableInPolyTime solve ScopeCode Result :=
  Semantic.solveWith_poly.comp prepare_poly

private theorem scope_poly : ComputableInPolyTime Roots.preparedScope Raw ScopeCode := by
  let s := (snd B (encPair ScopeCode R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem foldPrepared_poly : ComputableInPolyTime foldPrepared Raw C :=
  (fst B (encPair ScopeCode R)).ite (const ([[]] : CNF Nat)) (foldedScope_poly.comp scope_poly)

theorem foldCNF_poly : ComputableInPolyTime foldCNF C C :=
  foldPrepared_poly.comp WitnessSplit.prepare_poly

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair ScopeCode R)).ite (const (some false)) (solve_poly.comp scope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp WitnessSplit.prepare_poly) Semantic.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands
