import ResidualPhaseRelativeBorderPortChainWireQuotient

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableArity computableInPolyTime_tableRows)
open ParityReach (Edge encEdge encEdges)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Names := encList N
private abbrev Rows := encList (encList B)
private abbrev C := encConstraint encTable N
private abbrev E := encodeTables
private abbrev I := encPair N N
private abbrev G := encPair N I
private abbrev Pool := encList G
private abbrev Query := encPair I C
private abbrev Context := encPair encCNF encEdges

set_option maxHeartbeats 1900000

theorem view_poly : ComputableInPolyTime view C (encOption G) := by
  let names := encConstraint_scope_polyTime (id' (encIn := C))
  let table := encConstraint_rel_polyTime (id' (encIn := C))
  have arity := beq (computableInPolyTime_tableArity.comp table) (const 3)
  have rows := beq (computableInPolyTime_tableRows.comp table) (const (encOut := Rows) LocalWires.orRows)
  have size := beq ((length_list N).comp names) (const (encOut := U) 3)
  let label (i : Nat) := listGetDWithInput names (const (encOut := U) i) 0
  have out := (optionSome G).comp ((label 0).prod ((label 1).prod (label 2)))
  exact (bool_and' (bool_and' arity rows) size).ite out (const none)

attribute [local irreducible] view

private theorem mentions_poly : ComputableInPolyTime (fun q : Inputs × Constraint Table Nat => mentions q.1 q.2)
    Query B := by
  let ins := fst I C
  let names := encConstraint_scope_polyTime (snd I C)
  exact bool_or' (contains names ins.fst') (contains names ins.snd')

private theorem recognizes_poly :
    ComputableInPolyTime (fun q : Inputs × Constraint Table Nat => recognizes q.1 q.2) Query B := by
  let key := (fst Query G).fst'
  let found := snd Query G
  let out := found.fst'
  have body := bool_and' (bool_and' (beq found.snd' key) (bool_not.comp (beq out key.fst')))
    (bool_not.comp (beq out key.snd'))
  have machine := (view_poly.comp (snd I C)).optionElimWithInput
    (body := fun q g => g.2==q.1 && g.1!=q.1.1 && g.1!=q.1.2) (const false) body
  exact machine.of_enc_eq (fun q => by cases h : view q.2 <;> simp [recognizes,h])

private theorem peer_poly : ComputableInPolyTime (fun q : Inputs × Constraint Table Nat => peer q.1 q.2) Query B :=
  mentions_poly.ite recognizes_poly (const true)

theorem privatePair_poly : ComputableInPolyTime (fun q : Tables × Inputs => privatePair q.1 q.2)
    (encPair E I) B := by
  let input := encPair E I
  let key := snd E I
  have diff := bool_not.comp (beq key.fst' key.snd')
  let q := (fst input C).snd'.prod (snd input C)
  have all := allWithInput (test := fun (p : Tables × Inputs) c => peer p.2 c) (fst E I)
    (peer_poly.comp q)
  exact bool_and' diff all

attribute [local irreducible] privatePair

theorem peel_poly : ComputableInPolyTime (fun q : Tables × Constraint Table Nat => peel q.1 q.2)
    (encPair E C) (encOption G) := by
  let input := encPair E C
  let q := (fst input G).fst'.prod (snd input G).snd'
  let keep := (optionSome G).comp (snd input G)
  have keepIf := (privatePair_poly.comp q).ite keep (const none)
  have machine := (view_poly.comp (snd E C)).optionElimWithInput
    (body := fun (q : Tables × Constraint Table Nat) (g : GateView) =>
      if privatePair q.1 g.2 then some g else none) (const none) keepIf
  exact machine.of_enc_eq (fun q => by cases h : view q.2 <;> simp [peel,h])

attribute [local irreducible] peel

theorem residue_poly : ComputableInPolyTime residue E E := by
  have predicate := peel_poly.optionElimWithInput (body := fun _ _ => false) (const (encOut := B) true)
    (const (encOut := B) false)
  have filterable : ComputableInPolyTime (fun q : Tables × Constraint Table Nat => (peel q.1 q.2).isNone)
      (encPair E C) B :=
    predicate.of_enc_eq (fun q => by cases peel q.1 q.2 <;> simp)
  exact filterWithInput (test := fun (f : Tables) c => (peel f c).isNone) id' filterable

theorem peeled_poly : ComputableInPolyTime peeled E Pool := by
  let single := cons' (snd (encPair E C) G) (const [])
  have block := peel_poly.optionElimWithInput (body := fun _ g => [g]) (const []) single
  have machine : ComputableInPolyTime
      (fun q : Tables × Constraint Table Nat => match peel q.1 q.2 with | none => [] | some g => [g])
      (encPair E C) Pool :=
    block.of_enc_eq (fun q => by cases peel q.1 q.2 <;> simp)
  have build := flatMapWithInput
    (f := fun (f : Tables) c => match peel f c with | none => [] | some g => [g]) id' machine
  apply build.of_enc_eq
  intro f
  have eq (cs : Tables) :
      (cs.flatMap fun c => match peel f c with | none => [] | some g => [g])=cs.filterMap (peel f) := by
    induction cs with
    | nil => rfl
    | cons c cs ih => cases h : peel f c <;> simp [h,ih]
  exact congrArg Pool (eq f).symm

private theorem link_poly : ComputableInPolyTime (fun q : List GateView × GateView => link q.1 q.2)
    (encPair Pool G) encEdges := by
  let input := encPair Pool G
  let ctx := fst input G
  let other := snd input G
  have hits := filterWithInput (test := fun (q : List GateView × GateView) w => w.2==q.2.2)
    (fst Pool G) (beq other.snd' ctx.snd'.snd')
  have mark := ctx.snd'.fst'.prod (other.fst'.prod (const (encOut := B) false))
  exact mapWithInput (f := fun (q : List GateView × GateView) w => (q.2.1,w.1,false)) hits mark

attribute [local irreducible] peeled

theorem edges_poly : ComputableInPolyTime edges E encEdges :=
  (flatMapWithInput (f := fun vs v => link vs v) (id' (encIn := Pool)) link_poly).comp peeled_poly

private theorem context_poly : ComputableInPolyTime context E encCNF := by
  let scope := encConstraint_scope_polyTime (id' (encIn := C))
  have names : ComputableInPolyTime (fun f : Tables => f.vars) E Names :=
    (flatten N).comp (map scope)
  have unit : ComputableInPolyTime (fun v : Nat => [(v,true)] : Nat → Clause Nat) N (encList (encPair N B)) :=
    cons' (id'.prod (const true)) (const [])
  exact (map unit).comp names

private theorem relabel_poly : ComputableInPolyTime
    (fun q : (CNF Nat × List Edge) × Constraint Table Nat =>
      q.2.relabel (HornPair.representative q.1.1 q.1.2)) (encPair Context C) C := by
  let data := encPair Context C
  let ctx := fst data N
  let var := snd data N
  let query := ctx.fst'.fst'.prod (ctx.fst'.snd'.prod var)
  have rename := (HornPair.assignmentAt_poly.comp query).fst'
  have names := mapWithInput (f := fun (q : (CNF Nat × List Edge) × Constraint Table Nat) v =>
    HornPair.representative q.1.1 q.1.2 v) (encConstraint_scope_polyTime (snd Context C)) rename
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime (snd Context C)) names

attribute [local irreducible] edges residue context

theorem compact_poly : ComputableInPolyTime compact E E := by
  have data : ComputableInPolyTime (fun f : Tables => (context f,edges f)) E Context :=
    context_poly.prod edges_poly
  have machine := mapWith (encIn := E) (encA := C) (encB := C) (encP := Context)
    relabel_poly data residue_poly
  exact machine.of_enc_eq (fun _ => rfl)

attribute [local irreducible] compact

theorem decideTables_poly : ComputableInPolyTime decideTables E (encOption B) :=
  ScopeConjunction.decideTables_poly.comp compact_poly

attribute [local irreducible] decideTables

theorem solve_poly : ComputableInPolyTime solve encodeNet (encOption B) := by
  have found := (optionSome B).comp (snd encodeNet B)
  have tested := decideTables_poly.comp BinaryExact.unlifted_poly
  have machine := tested.optionElimWithInput (body := fun _ b => some b) OverlapSubsumption.solve_poly found
  have branch : ComputableInPolyTime (fun net : Network =>
      match decideTables (BinaryExact.unlifted net) with
      | some b => some b
      | none => OverlapSubsumption.solve net) encodeNet (encOption B) :=
    machine.of_enc_eq (fun net => by cases h : decideTables (BinaryExact.unlifted net) <;> simp [h])
  exact narrow_poly.ite branch (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.WireContraction
