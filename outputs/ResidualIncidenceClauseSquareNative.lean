import ResidualIncidenceClauseSquareObstruction

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Y := encUnary
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Ns := encList N
private abbrev C := encPair B B
private abbrev CC := encPair C C
private abbrev NN := encPair N N
private abbrev Rt := encList CC
private abbrev Entry := encPair NN Rt
private abbrev Entries := encList Entry
private abbrev Row := encPair R Y
private abbrev Rows := encList Row
abbrev encSquare : SquareInput ↪ List Bool := encPair Ns Entries

private theorem variable_id_poly : ComputableInPolyTime variableId N N := by
  exact binary_mul' (const 2) id'

private theorem clause_id_poly : ComputableInPolyTime clauseId N N :=
  binary_add' variable_id_poly (const 1)

private theorem clause_index_poly :
    ComputableInPolyTime (fun q : Clause Nat × Nat => clauseId q.2) Row N :=
  clause_id_poly.comp (unary_to_binary.comp (snd R Y))

private theorem slot_poly :
    ComputableInPolyTime (fun p : Clause Nat × Choice => slot p.1 p.2) (encPair R C) (encOption L) := by
  have index : ComputableInPolyTime (fun a : Choice => (choiceIndex a).val) C Y := .of_finite _
  exact getElem? (fst R C) (index.comp (snd R C))

private theorem var_list_poly : ComputableInPolyTime (fun r : Clause Nat => r.map Prod.fst) R Ns :=
  map (fst N B)

private theorem local_vars_poly : ComputableInPolyTime localVars R Ns :=
  (AutarkyProfile.dedup_poly N).comp var_list_poly

private theorem bit_domain_poly : ComputableInPolyTime bitDomain N Entry :=
  (variable_id_poly.prod variable_id_poly).prod (const [((false,false),(false,false)),((false,true),(false,true))])

attribute [local irreducible] slot in
private theorem row_domain_poly : ComputableInPolyTime rowDomain Row Entry := by
  let read := slot_poly.comp ((fst Row C).fst'.prod (snd Row C))
  let okay := optionIsSome read
  let enabled := filterWithInput (test := fun (p : Clause Nat × Nat) a => (slot p.1 a).isSome)
    (const (encOut := encList C) choices) okay
  let repeated := map ((id' (encIn := C)).prod id')
  exact (clause_index_poly.prod clause_index_poly).prod (repeated.comp enabled)

attribute [local irreducible] slot in
private theorem allowed_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Nat) × (Choice × Choice) =>
      allowed p.1.1 p.1.2 p.2.1 p.2.2) (encPair (encPair R N) CC) B := by
  let input := encPair (encPair R N) CC
  let bank := fst (encPair R N) CC
  let symbols := snd (encPair R N) CC
  let chosen := slot_poly.comp (bank.fst'.prod symbols.fst')
  let src := fst input L
  let l := snd input L
  let ok := bool_or' (bne l.fst' src.fst'.snd') (beq l.snd' src.snd'.snd'.snd')
  let satisfied := optionElimWithInput (body := fun (p : (Clause Nat × Nat) × (Choice × Choice)) l =>
    (l.1 != p.1.2) || (l.2 == p.2.2.2)) chosen (const false) ok
  let result := bool_and' (bool_not.comp symbols.snd'.fst') satisfied
  apply result.of_enc_eq
  intro p
  change B (allowed p.1.1 p.1.2 p.2.1 p.2.2) =
    B (!p.2.2.1 && Option.elim (slot p.1.1 p.2.1) false (fun l => (l.1 != p.1.2) || (l.2 == p.2.2.2)))
  unfold allowed
  cases slot p.1.1 p.2.1 <;> rfl

attribute [local irreducible] allowed in
private theorem spoke_poly :
    ComputableInPolyTime (fun p : (Clause Nat × Nat) × Nat => spoke p.1 p.2) (encPair Row N) Entry := by
  let src := encPair Row N
  let p := fst src CC
  let accept := allowed_poly.comp ((p.fst'.fst'.prod p.snd').prod (snd src CC))
  let cells := filterWithInput (test := fun (p : (Clause Nat × Nat) × Nat) (c : Choice × Choice) =>
    allowed p.1.1 p.2 c.1 c.2) (const (encOut := Rt) choicePairs) accept
  let source := clause_index_poly.comp (fst Row N)
  let target := variable_id_poly.comp (snd Row N)
  exact (source.prod target).prod cells

attribute [local irreducible] localVars rowDomain spoke in
private theorem constraints_poly : ComputableInPolyTime constraints Row Entries := by
  let active := local_vars_poly.comp (fst R Y)
  exact cons' row_domain_poly (mapWithInput (f := fun p x => spoke p x) active spoke_poly)

private theorem all_vars_poly : ComputableInPolyTime (fun f : CNF Nat => f.vars.dedup) F Ns :=
  (AutarkyProfile.dedup_poly N).comp ((map (fst N B)).comp (flatten L))

attribute [local irreducible] constraints bitDomain variableId clauseId in
theorem build_poly : ComputableInPolyTime build F encSquare := by
  let ids := fst Ns Rows
  let rs := snd Ns Rows
  let vs := (map variable_id_poly).comp ids
  let rids := (map clause_index_poly).comp rs
  let bits := (map bit_domain_poly).comp ids
  let spokes := flatMapWithInput (f := fun (_ : List Nat × List (Clause Nat × Nat)) q => constraints q) rs
    (constraints_poly.comp (snd (encPair Ns Rows) Row))
  exact ((listAppend' vs rids).prod (listAppend' bits spokes)).comp (all_vars_poly.prod (zipIdx R))

private theorem hard_source_poly : ComputableInPolyTime hardSource F F :=
  SupportBlindReduction.reduceThreeSAT_poly

theorem hard_square_poly : ComputableInPolyTime hardSquare F encSquare := build_poly.comp hard_source_poly

theorem unresolved_hard : NPHard encSquare UnresolvedSAT :=
  ThreeSAT_npHard.trans ⟨hardSquare,hard_square_poly,hard_square_exact⟩

theorem P_eq_NP_of_hard_image_solver {decideSquare : SquareInput → Bool}
    (poly : ComputableInPolyTime decideSquare encSquare B)
    (correct : ∀ f : CNF Nat, decideSquare (hardSquare f) = true ↔ ∃ a, SquareModel (hardSquare f) a)
    {A : Type} (encA : A ↪ List Bool) : P encA = NP encA := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ encA
  refine ⟨fun f => decideSquare (hardSquare f),poly.comp hard_square_poly,?_⟩
  intro f
  have target : hardSquare f ∈ UnresolvedSAT ↔ ∃ a, SquareModel (hardSquare f) a := by
    change (∃ a, SquareModel (hardSquare f) a) ∧ solveSquareInput (hardSquare f) = none ↔ _
    simp only [hard_square_abstains,and_true,eq_self]
  exact ((hard_square_exact f).trans target).trans (correct f).symm

#print axioms build_poly
#print axioms hard_square_poly
#print axioms unresolved_hard
#print axioms P_eq_NP_of_hard_image_solver

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
