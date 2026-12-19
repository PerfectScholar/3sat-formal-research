import ResidualPhaseRelativeBorderTwiceInteriorRun

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NeutralCycle (Gate contained)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev V := encNat
private abbrev D := encList V
private abbrev G := encPair V (encPair V V)
private abbrev S := encList G
private abbrev Q := encPair C S
private abbrev Patch := List Gate × List Nat
private abbrev P := encPair S D

set_option maxHeartbeats 1100000

private theorem gateNames_poly : ComputableInPolyTime gateNames G D :=
  cons' (fst V (encPair V V))
    (cons' ((snd V (encPair V V)).fst') (cons' ((snd V (encPair V V)).snd') (const [])))

private theorem around_poly : ComputableInPolyTime (fun p : List Gate × Nat => around p.1 p.2) (encPair S V) S :=
  filterWithInput (test := fun (p : List Gate × Nat) g => (gateNames g).contains p.2)
    (fst S V) (contains (gateNames_poly.comp (snd (encPair S V) G)) (fst (encPair S V) G).snd')

private theorem contained_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => contained p.1 p.2)
    (encPair R R) encBool :=
  allWithInput (fst R R) (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

private theorem cover_poly : ComputableInPolyTime (fun p : (CNF Nat × List Gate) × Nat =>
    localCovered p.1.1 p.1.2 p.2) (encPair Q V) encBool := by
  let query := encPair (encPair C C) R
  have witness := anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) q => contained q p.2)
    (fst (encPair C C) R).snd' (contained_poly.comp ((snd query R).prod (fst query R).snd'))
  have tests := allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.any (fun q => contained q r))
    (fst C C) witness
  have single := cons' (snd Q V) (const [])
  have localRows := TwoTerminal.localRows_poly.comp ((fst Q V).fst'.prod single)
  exact tests.comp (localRows.prod (NeutralCycle.rows_poly.comp (fst Q V).snd'))

private theorem known_poly : ComputableInPolyTime (fun p : (CNF Nat × List Gate) × Nat =>
    known p.1.1 p.1.2 p.2) (encPair Q V) encBool := by
  let original := fst Q V
  let name := snd Q V
  have uses := around_poly.comp (original.snd'.prod name)
  have few := unary_le' (length_list G) (const 2)
  have distinct := beq ((length_list V).comp ((AutarkyProfile.dedup_poly V).comp gateNames_poly)) (const 3)
  have well := allWithInput (test := fun (_ : List Gate) g => (gateNames g).dedup.length == 3)
    id' (distinct.comp (snd S G))
  have cover := cover_poly.comp ((original.fst'.prod uses).prod name)
  exact bool_and' (bool_and' (few.comp uses) (well.comp uses)) cover

private theorem seed_poly : ComputableInPolyTime (fun p : CNF Nat × List Gate => seed p.1 p.2) Q D :=
  filterWithInput (test := fun (p : CNF Nat × List Gate) v => known p.1 p.2 v)
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst C S)) known_poly

private theorem room_poly : ComputableInPolyTime (fun p : List Nat × Gate => room p.1 p.2)
    (encPair D G) encBool := by
  let enc := encPair D G
  have retained := filterWithInput (test := fun (p : List Nat × Gate) v => p.1.contains v)
    (gateNames_poly.comp (snd D G)) (contains (fst enc V).fst' (snd enc V))
  exact (unary_le' (const 2) (length_list V)).comp retained

theorem trim_poly : ComputableInPolyTime (fun p : Patch => trim p.1 p.2) P D := by
  let env := encPair P V
  let source := fst P V
  have hits := around_poly.comp (source.fst'.prod (snd P V))
  have test := allWithInput (test := fun (p : Patch × Nat) g => room p.1.2 g)
    hits (room_poly.comp ((fst env G).fst'.snd'.prod (snd env G)))
  exact filterWithInput (test := fun (p : Patch) v => (around p.1 v).all (room p.2)) (snd S D) test

private def advance (x : Patch) : Patch := (x.1,trim x.1 x.2)

private theorem advance_iterate (x : Patch) (n : Nat) :
    advance^[n] x=(x.1,(trim x.1)^[n] x.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,advance,Function.iterate_succ_apply']

theorem settled_poly : ComputableInPolyTime (fun p : Patch => settled p.1 p.2) P D := by
  have count := (length_list V).comp (snd S D)
  have step : ComputableInPolyTime advance P P := (fst S D).prod trim_poly
  have loop := (iterate_spec count id' step
    (fun (p : Patch) _ state => state.1=p.1 ∧ state.2.Sublist p.2)
    (fun _ => ⟨rfl,List.Sublist.refl _⟩)
    (fun p _ state _ h => ⟨h.1,(show (trim state.1 state.2).Sublist state.2 from List.filter_sublist).trans h.2⟩)
    PolyBounded.self (fun p _ state _ h => by
      rw [length_encPair state,length_encPair p,h.1]
      have bound : (D state.2).length≤(D p.2).length := length_encList_sublist V h.2
      omega)).1
  apply ((snd S D).comp loop).of_enc_eq
  intro p
  change D (settled p.1 p.2)=D (advance^[p.2.length] p).2
  rw [advance_iterate]
  rfl

theorem prepareWith_poly : ComputableInPolyTime (fun p : CNF Nat × List Gate => prepareWith p.1 p.2) Q C :=
  TwoTerminal.outsideRows_poly.comp ((fst C S).prod (settled_poly.comp ((snd C S).prod seed_poly)))

attribute [local irreducible] prepareWith NeutralCycle.ordered NeutralCycle.reorderSolve

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  unfold prepare
  exact prepareWith_poly.comp (id'.prod NeutralCycle.ordered_poly)

theorem run_poly : ComputableInPolyTime run C C :=
  (iterate_spec (length_list R) id' prepare_poly (fun (f : CNF Nat) _ g => g.Sublist f)
    (fun _ => List.Sublist.refl _) (fun _ _ g _ h => (prepare_sublist g).trans h)
    PolyBounded.self (fun _ _ _ _ h => length_encList_sublist R h)).1

theorem solve_poly : ComputableInPolyTime solve C (encOption encBool) := by
  unfold solve
  exact NeutralCycle.reorderSolve_poly.comp run_poly

end CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior
