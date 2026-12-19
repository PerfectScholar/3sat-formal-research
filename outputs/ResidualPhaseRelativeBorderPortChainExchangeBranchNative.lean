import ResidualPhaseRelativeBorderPortChainExchangeBranchSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.GuardPolyTime

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableArity computableInPolyTime_tableRows)
open Cslib.Complexity.CSP.EdgeSolver (computableInPolyTime_checkConstraint)

private abbrev V := encNat
private abbrev L := encPair V encBool
private abbrev A := encList L
private abbrev D := encList V
private abbrev B := encList encBool
private abbrev E := encodeTables
private abbrev T := encTable
private abbrev C := encConstraint T V
private abbrev P := encPair E D

set_option maxHeartbeats 1200000

private theorem permits_poly : ComputableInPolyTime (fun p : Pins × (Nat × Bool) =>
    permits p.1 p.2.1 p.2.2) (encPair A L) encBool := by
  let known := fst (encPair A L) L
  let pin := snd (encPair A L) L
  have check := bool_or' (bool_not.comp (beq pin.fst' known.snd'.fst'))
    (beq pin.snd' known.snd'.snd')
  exact allWithInput (test := fun (q : Pins × (Nat × Bool)) (p : Nat × Bool) =>
    (p.1 != q.2.1) || (p.2==q.2.2))
    (fst A L) check

private theorem rowFits_poly : ComputableInPolyTime (fun p : Pins × List Nat × List Bool =>
    rowFits p.1 p.2.1 p.2.2) (encPair A (encPair D B)) encBool := by
  let input := encPair A (encPair D B)
  let indexed := encPair V encUnary
  let query := fst input indexed
  let entry := snd input indexed
  have value := listGetDWithInput query.snd'.snd' entry.snd' false
  have checker := permits_poly.comp (query.fst'.prod (entry.fst'.prod value))
  exact allWithInput (test := fun (s : Pins × List Nat × List Bool) (p : Nat × Nat) =>
    permits s.1 p.1 (s.2.2.getD p.2 false))
    ((zipIdx V).comp (snd A (encPair D B)).fst') checker

private theorem restrict_poly : ComputableInPolyTime (fun p : Pins × Constraint Table Nat =>
    restrict p.1 p.2) (encPair A C) C := by
  let input := encPair A C
  let source := snd A C
  have relation := encConstraint_rel_polyTime source
  have names := encConstraint_scope_polyTime source
  have rows := computableInPolyTime_tableRows.comp relation
  let query := fst input B
  have test := rowFits_poly.comp (query.fst'.prod ((names.comp query).prod (snd input B)))
  have kept := filterWithInput (test := fun (p : Pins × Constraint Table Nat) w =>
    rowFits p.1 p.2.scope w) rows test
  have fields := (computableInPolyTime_tableArity.comp relation).prod kept
  have newRelation : ComputableInPolyTime (fun p : Pins × Constraint Table Nat =>
      (restrict p.1 p.2).rel) input T := fields.of_enc_eq (fun _ => rfl)
  exact encConstraint_mk_polyTime newRelation names

theorem condition_poly : ComputableInPolyTime (fun p : Pins × Tables => condition p.1 p.2)
    (encPair A E) E :=
  mapWith restrict_poly (fst A E) (snd A E)

private theorem bad_poly : ComputableInPolyTime bad E E := by
  have empty := (listIsEmpty' B).comp
    (computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (id' (encIn := C))))
  exact filter (bool_and' (bool_not.comp empty) (bool_not.comp computableInPolyTime_checkConstraint))

theorem selected_poly : ComputableInPolyTime selected E D := by
  have head := listHeadDWithInput (encConstraint_scope_polyTime (id' (encIn := C))) (const 0)
  have roots := (map head).comp bad_poly
  have formula : ComputableInPolyTime nameFormula D encCNF :=
    map (cons' (id'.prod (const true)) (const []))
  exact (CNF.computableInPolyTime_distinctVars V).comp (formula.comp roots)

theorem prepare_poly : ComputableInPolyTime prepare encodeNet P := by
  have f := ParityLift.lift_poly.comp tables_poly
  exact f.prod (selected_poly.comp f)

theorem capCheck_poly : ComputableInPolyTime capCheck E encBool := by
  have names := Cslib.Complexity.CSP.computableInPolyTime_vars T V
  have uses := countWithInput (names.comp (fst E V)) (snd E V)
  exact allWithInput (test := fun (f : Tables) v => decide (f.vars.count v≤2))
    names (unary_le' uses (const 2))

theorem within_poly : ComputableInPolyTime within P encBool := by
  have count := (length_list V).comp (snd E D)
  have r := (length_list C).comp (fst E D)
  exact binary_le' (binary_two_pow.comp count) (binary_add' (unary_to_binary.comp r) (const 1))

private theorem searchWidth_poly : ComputableInPolyTime searchWidth P encUnary :=
  within_poly.ite ((length_list V).comp (snd E D)) (const 0)

private theorem affordable : PolyBounded (fun p : Prepared => (P p).length)
    (fun p => 2^searchWidth p) := by
  apply (PolyBounded.self.add (.const 1)).mono
  intro p
  have length : p.1.length≤(E p.1).length := length_le_length_encList C p.1
  have cap : p.1.length≤(P p).length := by
    change _≤(encPair E D p).length
    rw [length_encPair]
    omega
  by_cases budget : within p=true
  · have h : 2^p.2.length≤p.1.length+1 := of_decide_eq_true budget
    simpa [searchWidth,budget] using h.trans (Nat.add_le_add_right cap 1)
  · simp [searchWidth,budget]

theorem probe_poly : ComputableInPolyTime probe (encPair P encBits) encBool := by
  let context := fst P encBits
  let phase := bitsToList.comp (snd P encBits)
  have pin := (ComputableInPolyTime.zip V encBool).comp (context.snd'.prod phase)
  have query := condition_poly.comp (pin.prod context.fst')
  exact (optionGetD encBool).comp ((solveTables_poly.comp query).prod (const false))

theorem search_poly : ComputableInPolyTime search P encBool := by
  have words := bitsEnumList_of_polyBounded searchWidth_poly affordable
  exact anyWithInput (test := fun p w => probe (p,w)) words probe_poly

theorem solve_poly : ComputableInPolyTime solve encodeNet (encOption encBool) := by
  have tableCheck := (capCheck_poly.comp (fst E D)).comp prepare_poly
  have budget := within_poly.comp prepare_poly
  have answer := (optionSome encBool).comp (search_poly.comp prepare_poly)
  exact narrow_poly.ite ((bool_and' tableCheck budget).ite answer (const none)) (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
