import ResidualColourPaletteBoundaryGateWitnessFunctionalReach

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build build_poly encOracle precedes precedes_poly)
open Support (Table Scope Setup)
open CanonicalResidual.WideRelativeCompletion.Components.Answers (mergeAnswers)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

set_option maxRecDepth 6500
set_option maxHeartbeats 2050000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := GuardImplicationTable.encRows
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev A := encPair Z Z
private abbrev As := encList A
private abbrev J := encPair D Zs
private abbrev O := encOracle
private abbrev H := encPair D C
private abbrev G := encPair (encPair D L) R
private abbrev F := encPair (encPair D R) L
private abbrev Q := encPair J As
private abbrev Result := encOption B

private theorem name_poly : ComputableInPolyTime WitnessBinary.name L N := by
  have sign : ComputableInPolyTime (fun p : Lit => if p.2 then 1 else 0) L N :=
    (snd N B).ite (const 1) (const 0)
  exact binary_add' (binary_mul' (const 2) (fst N B)) sign

private theorem offer_poly : ComputableInPolyTime WitnessBinary.offer L L :=
  name_poly.prod (const true)

theorem support_poly : ComputableInPolyTime support G R := by
  let head := fst G L
  have test := Support.allowed_pair_poly.comp (head.fst'.fst'.prod (head.fst'.snd'.prod (snd G L)))
  have allowed := filterWithInput (test := fun (q : (Table × Lit) × Clause Nat) l =>
    Support.allowedPair q.1.1 q.1.2 l) (snd (encPair D L) R) test
  exact (CanonicalResidual.AutarkyProfile.dedup_poly L).comp allowed

theorem functional_poly : ComputableInPolyTime functional (encPair (encPair D Z) Z) B := by
  let input := encPair (encPair D Z) Z
  let p := fst input L
  let targets := support_poly.comp ((p.fst'.fst'.prod (snd input L)).prod p.snd'.fst')
  let test := unary_le' ((length_list L).comp targets) (const 1)
  have checks := allWithInput
    (test := fun (q : (Table × Row) × Row) l => Decidable.decide ((support ((q.1.1,l),q.2.1)).length ≤ 1))
    (fst (encPair D Z) Z).snd'.fst' test
  exact bool_and' (bool_not.comp (beq (fst (encPair D Z) Z).snd'.snd' (snd (encPair D Z) Z).snd')) checks

attribute [local irreducible] functional support

theorem arcs_poly : ComputableInPolyTime arcs J As := by
  let env := encPair J Z
  let p := fst env Z
  let test := functional_poly.comp ((p.fst'.fst'.prod p.snd').prod (snd env Z))
  have others := filterWithInput (test := fun (q : Seed × Row) v => functional ((q.1.1,q.2),v))
    (fst J Z).snd' test
  have each := mapWithInput (f := fun (q : Seed × Row) v => (q.2,v)) others
    (p.snd'.prod (snd env Z))
  exact flatMapWithInput
    (f := fun (s : Seed) u => (s.2.filter fun v => functional ((s.1,u),v)).map (u,·))
    (snd D Zs) each

theorem topology_poly : ComputableInPolyTime topology As C := by
  let left := ((fst Z Z).snd').prod (const (encOut := B) false)
  let right := ((snd Z Z).snd').prod (const (encOut := B) true)
  exact map (cons' left (cons' right (const [])))

theorem force_poly : ComputableInPolyTime force F R := by
  let left := fst (encPair D R) L
  let p := snd (encPair D R) L
  have options := support_poly.comp ((left.fst'.prod p).prod left.snd')
  have first := listTakeWithInput options (const 1)
  exact cons' ((name_poly.comp p).prod (const false)) ((map offer_poly).comp first)

theorem links_poly : ComputableInPolyTime links (encPair D A) C := by
  let p := fst (encPair D A) L
  let targets := p.fst'.prod p.snd'.snd'.fst'
  exact mapWithInput (f := fun (q : Table × Arc) l => force ((q.1,q.2.2.1),l))
    (snd D A).fst'.fst' (force_poly.comp (targets.prod (snd (encPair D A) L)))

private theorem letters_poly : ComputableInPolyTime letters J R :=
  (CanonicalResidual.AutarkyProfile.dedup_poly L).comp
    ((flatten L).comp ((map (fst R N)).comp (snd D Zs)))

private theorem collisions_poly : ComputableInPolyTime (fun s : Seed => WitnessBinary.constraints (s.1,letters s)) J C := by
  have singleton : ComputableInPolyTime (fun s : Seed => [letters s]) J C := cons' letters_poly (const [])
  have f := WitnessBinary.formula_poly.comp ((fst D Zs).prod singleton)
  apply (listDropWithInput f (const 1)).of_enc_eq
  intro s
  have identity : WitnessBinary.alphabet [letters s] = letters s := by
    simp [WitnessBinary.alphabet,letters]
  change C (WitnessBinary.constraints (s.1,letters s)) = C (List.drop 1 (WitnessBinary.formula (s.1,[letters s])))
  simp [WitnessBinary.formula,identity]

theorem compiled_poly : ComputableInPolyTime compiled Q C := by
  let p := fst Q A
  have arrows := flatMapWithInput (f := fun (q : Seed × List Arc) e => links (q.1.1,e))
    (snd J As) (links_poly.comp (p.fst'.fst'.prod (snd Q A)))
  exact listAppend' (collisions_poly.comp (fst J As)) arrows

theorem root_poly : ComputableInPolyTime root (encPair Zs O) (encOption Z) := by
  let inp := encPair Zs O
  let env := encPair inp Z
  let earlier := fst env Z
  let v := ((snd env Z).snd').prod (const (encOut := B) true)
  let u := earlier.snd'.snd'.prod (const (encOut := B) true)
  have relation := precedes_poly.comp (earlier.fst'.snd'.prod (u.prod v))
  have coverage := allWithInput
    (test := fun (q : (List Row × Oracle) × Row) (v : Row) => precedes q.1.2 (q.2.2,true) (v.2,true))
    (fst inp Z).fst' relation
  exact findWithInput
    (test := fun (q : List Row × Oracle) (u : Row) => q.1.all fun v => precedes q.2 (u.2,true) (v.2,true))
    (fst Zs O) coverage

theorem possible_poly : ComputableInPolyTime possible (encPair O R) B := by
  let env := encPair O R
  let x := name_poly.comp (snd env L)
  let start := x.prod (const (encOut := B) true)
  let finish := x.prod (const (encOut := B) false)
  have rule := bool_not.comp (precedes_poly.comp ((fst env L).fst'.prod (start.prod finish)))
  exact anyWithInput (test := fun (q : Oracle × Clause Nat) p =>
    !precedes q.1 (WitnessBinary.offer p) (WitnessBinary.name p,false)) (snd O R) rule

attribute [local irreducible] arcs topology compiled possible root

theorem decideWith_poly : ComputableInPolyTime decideWith Q Result := by
  let rs := (fst J As).snd'
  have empty : ComputableInPolyTime (List.isEmpty : List Row → Bool) Zs B := by fun_prop
  have first := root_poly.comp (rs.prod (build_poly.comp (topology_poly.comp (snd J As))))
  let env := encPair Q Z
  let row := (snd Q Z).fst'
  let orc := build_poly.comp (compiled_poly.comp (fst Q Z))
  have finish := optionMapWithInput
    (f := fun (q : Seed × List Arc) v => possible (build (compiled q),v.1))
    first (possible_poly.comp (orc.prod row))
  unfold decideWith
  exact (empty.comp rs).ite (const (some true)) finish

theorem decide_poly : ComputableInPolyTime decide H Result := by
  have pair : ComputableInPolyTime (id (α := Row)) (encPair R U) Z :=
    ((fst R U).prod (unary_to_binary.comp (snd R U))).of_enc_eq (fun _ => rfl)
  have roster : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs :=
    ((map pair).comp (zipIdx R)).of_enc_eq (fun _ => by simp)
  have indexed : ComputableInPolyTime (fun s : Scope => (s.1,s.2.zipIdx)) H J := by
    exact (fst D C).prod (roster.comp (snd D C))
  exact (decideWith_poly.comp (id'.prod arcs_poly)).comp indexed

private theorem merge_poly : ComputableInPolyTime mergeAnswers (encList Result) Result := by
  let options := encList Result
  have rejected := contains (id' (encIn := options)) (const (some false))
  have accepted := allWithInput (test := fun (_ : List (Option Bool)) b => b == some true)
    (id' (encIn := options)) (beq (snd options Result) (const (some true)))
  unfold mergeAnswers
  exact rejected.ite (const (some false)) (accepted.ite (const (some true)) (const none))

attribute [local irreducible] decide

theorem attempt_poly :
    ComputableInPolyTime attempt (encPair B (encPair H R)) Result := by
  let Q := encPair B (encPair H R)
  let src := (snd B (encPair H R)).fst'
  let table := src.fst'
  let parts := WitnessSplit.components_poly.comp (table.prod (WitnessSplit.trim_poly.comp src))
  let per := decide_poly.comp ((table.comp (fst Q C)).prod (snd Q C))
  have results := mapWithInput
    (f := fun (q : Bool × Setup) rs => decide (q.2.1.1,rs)) parts per
  unfold attempt
  exact (fst B (encPair H R)).ite (const (some false)) (merge_poly.comp results)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp WitnessSplit.prepare_poly)
    (CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair.run_poly.comp
      ((const (encOut := encList N) []).prod id'))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach
