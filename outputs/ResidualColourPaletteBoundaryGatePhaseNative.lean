import ResidualColourPaletteBoundaryGatePhase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitConsequences
  (entails_poly rejects_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 6500
set_option maxHeartbeats 1350000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair (encPair L L) R
private abbrev Ps := encList P
private abbrev I := encPair Ps C
private abbrev O := GuardImplicationTable.encOracle
private abbrev F := encPair O L
private abbrev M := encPair L B
private abbrev Ms := encList M
private abbrev D := encPair Ps (encPair C O)
private abbrev Reply := encOption B

private theorem board_poly : ComputableInPolyTime board I C :=
  listAppend' ((fst C XORSAT.encoding).comp (HeadBudget.compile_packets_poly.comp (fst Ps C))) (snd Ps C)

private theorem narrow_poly : ComputableInPolyTime narrow C B := by
  change ComputableInPolyTime narrow (encList R) B
  exact allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 2)) id'
    (unary_le' ((length_list L).comp (snd (encList R) R)) (const 2))

@[fun_prop] private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

@[fun_prop] private theorem source_poly : ComputableInPolyTime Native.source N N := by unfold Native.source; fun_prop

@[fun_prop] private theorem carry_poly : ComputableInPolyTime Native.carry L L := by unfold Native.carry; fun_prop

private theorem forced_poly :
    ComputableInPolyTime (fun p : Phase × Literal Nat => forced p.1 p.2) (encPair F L) Reply := by
  let d := fst F L
  let x := snd F L
  let oracle := (fst O L).comp d
  let pin := (snd O L).comp d
  let guards := cons' pin (const [])
  let positive := entails_poly.comp (oracle.prod (guards.prod x))
  let negative := entails_poly.comp (oracle.prod (guards.prod (flip_poly.comp x)))
  exact positive.ite (const (some true)) (negative.ite (const (some false)) (const none))

private theorem inspect_poly :
    ComputableInPolyTime (fun p : Phase × HeadBudget.Packet => inspect p.1 p.2) (encPair F P) (encOption M) := by
  let J := encPair F P
  let d := fst F P
  let packet := snd F P
  let head := (fst (encPair L L) R).comp packet
  let left := carry_poly.comp ((fst L L).comp head)
  let right := carry_poly.comp ((snd L L).comp head)
  have x := optionMapWithInput (f := fun (q : Phase × HeadBudget.Packet) bit => (Native.carry q.2.1.2,bit))
    (forced_poly.comp (d.prod left)) ((right.comp (fst J B)).prod (snd J B))
  have y := optionMapWithInput (f := fun (q : Phase × HeadBudget.Packet) bit => (Native.carry q.2.1.1,bit))
    (forced_poly.comp (d.prod right)) ((left.comp (fst J B)).prod (snd J B))
  let keep := (optionSome M).comp (snd J M)
  refine (optionElimWithInput (body := fun (_ : Phase × HeadBudget.Packet) r => some r) x y keep).of_enc_eq ?_
  intro p
  apply congrArg (encOption M)
  let first := (forced p.1 (Native.carry p.2.1.1)).map (fun b => (Native.carry p.2.1.2,b))
  let second := (forced p.1 (Native.carry p.2.1.2)).map (fun b => (Native.carry p.2.1.1,b))
  change first.orElse (fun _ => second) = first.elim second some
  cases first <;> rfl

private theorem read_plan_poly : ComputableInPolyTime readPlan (encList (encOption M)) (encOption Ms) := by
  let J := encList (encOption M)
  have check := allWithInput (test := fun (_ : List (Option ChoiceBits)) x => x.isSome) id'
    (optionIsSome (snd J (encOption M)))
  have values := ComputableInPolyTime.map (optionGetDWithInput (id' (encIn := encOption M)) (const ((0,true),false)))
  exact check.ite ((optionSome Ms).comp values) (const none)

private theorem plan_poly :
    ComputableInPolyTime (fun p : Phase × List HeadBudget.Packet => plan p.1 p.2)
      (encPair F Ps) (encOption Ms) := by
  have data := fst F Ps
  have read := inspect_poly.comp ((data.comp (fst (encPair F Ps) P)).prod (snd (encPair F Ps) P))
  exact read_plan_poly.comp (mapWithInput (f := fun (p : Phase × List HeadBudget.Packet) row => inspect p.1 row)
    (snd F Ps) read)

private theorem choice_poly :
    ComputableInPolyTime (fun p : (Literal Nat × ChoiceBits) × Bool => choice p.1.1 p.1.2 p.2)
      (encPair (encPair L M) B) L := by
  let d := fst (encPair L M) B
  let pin := (fst L M).comp d
  let row := (snd L M).comp d
  let other := (fst L B).comp row
  let bit := (snd L B).comp row
  exact (snd (encPair L M) B).ite (bit.ite pin other) (bit.ite other (flip_poly.comp pin))

private abbrev E := encPair L Ms

private theorem substitution_poly :
    ComputableInPolyTime (fun p : (Literal Nat × List ChoiceBits) × Nat => substitution p.1.1 p.1.2 p.2)
      (encPair E N) L := by
  let J := encPair E N
  let d := fst E N
  let v := snd E N
  let pin := (fst L Ms).comp d
  let entries := (snd L Ms).comp d
  let index := binary_div' v (const 4)
  let even := beq (binary_mod' v (const 2)) (const 0)
  let isLeft := beq (binary_mod' v (const 4)) (const 1)
  let unchanged := v.prod (const (encOut := B) false)
  have padded := (ComputableInPolyTime.map (optionSome M)).comp entries
  have deref : ComputableInPolyTime (fun p : (Literal Nat × List ChoiceBits) × Nat => p.1.2[p.2 / 4]?)
      J (encOption M) := by
    apply (listGetD_binary (encA := encOption M) none padded index).of_enc_eq
    intro p
    simp only [Function.comp_apply,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases p.1.2[p.2 / 4]? <;> rfl
  let input := fst J M
  let hit := snd J M
  let lit := choice_poly.comp (((pin.comp input).prod hit).prod (isLeft.comp input))
  let binding := ((fst N B).comp lit).prod (bool_not.comp ((snd N B).comp lit))
  refine (even.ite
    unchanged
    (optionElimWithInput (body := fun (q : (Literal Nat × List ChoiceBits) × Nat) m =>
      let c := choice q.1.1 m (q.2 % 4 == 1)
      (c.1,!c.2)) deref unchanged binding)).of_enc_eq ?_
  intro p
  apply congrArg L
  by_cases h : p.2 % 2 = 0
  · simp [substitution,h]
  · simp only [substitution,beq_iff_eq,ite_eq_right h]
    cases p.1.2[p.2 / 4]? <;> rfl

private theorem rename_poly :
    ComputableInPolyTime (fun p : (Literal Nat × List ChoiceBits) × Literal Nat =>
      SignedPropagationSubstitution.rename (substitution p.1.1 p.1.2) p.2) (encPair E L) L := by
  let l := snd E L
  let read := substitution_poly.comp ((fst E L).prod ((fst N B).comp l))
  let direct := (snd N B).comp l
  exact ((fst N B).comp read).prod (((snd N B).comp read).ite (bool_not.comp direct) direct)

private theorem reduced_board_poly :
    ComputableInPolyTime (fun p : ((Literal Nat × List ChoiceBits) × CNF Nat) =>
      [[p.1.1]] ++ p.2.map (fun c => c.map (SignedPropagationSubstitution.rename (substitution p.1.1 p.1.2))))
      (encPair E C) C := by
  let F₁ := encPair E C
  let d := (fst E C).comp (fst F₁ R)
  have each := rename_poly.comp ((d.comp (fst (encPair F₁ R) L)).prod (snd (encPair F₁ R) L))
  have row := mapWithInput (f := fun (q : ((Literal Nat × List ChoiceBits) × CNF Nat) × Clause Nat) l =>
    SignedPropagationSubstitution.rename (substitution q.1.1.1 q.1.1.2) l)
    (snd F₁ R) each
  have rows := mapWithInput (f := fun (q : (Literal Nat × List ChoiceBits) × CNF Nat) c =>
    c.map (SignedPropagationSubstitution.rename (substitution q.1.1 q.1.2))) (snd E C) row
  let pin := (fst L Ms).comp (fst E C)
  exact cons' (cons' pin (const [])) rows

private theorem prepare_poly : ComputableInPolyTime prepare I D := by
  let stored := (fst Ps C).prod board_poly
  let shared := snd Ps C
  exact ((fst Ps C).prod (shared.prod (GuardImplicationTable.build_poly.comp shared))).comp stored

private theorem check_poly :
    ComputableInPolyTime (fun p : Prepared × Literal Nat => check p.1 p.2) (encPair D L) Reply := by
  let J := encPair D L
  let data := fst D L
  let ps := (fst Ps (encPair C O)).comp data
  let both := (snd Ps (encPair C O)).comp data
  let C₁ := (fst C O).comp both
  let oracle := (snd C O).comp both
  let pin := snd D L
  let dead := rejects_poly.comp (oracle.prod (cons' pin (const [])))
  let report := plan_poly.comp ((oracle.prod pin).prod ps)
  let input := fst J Ms
  let selected := ((pin.comp input).prod (snd J Ms)).prod (C₁.comp input)
  have finish := Cslib.Complexity.TwoSAT.computableInPolyTime_solve.comp (reduced_board_poly.comp selected)
  exact dead.ite (const (some false)) (optionMapWithInput
    (f := fun (q : Prepared × Literal Nat) (rec : List ChoiceBits) =>
      Cslib.Complexity.TwoSAT.solve ([[q.2]] ++ q.1.2.1.map (fun c =>
        c.map (SignedPropagationSubstitution.rename (substitution q.2 rec))))) report finish)

private theorem unite_poly : ComputableInPolyTime unite (encPair Reply Reply) Reply := by
  let a := fst Reply Reply
  let b := snd Reply Reply
  let yes := const (encIn := encPair Reply Reply) (encOut := Reply) (some true)
  let no := const (encIn := encPair Reply Reply) (encOut := Reply) (some false)
  let yesEither := bool_or' (beq a yes) (beq b yes)
  let noBoth := bool_and' (beq a no) (beq b no)
  refine (yesEither.ite yes (noBoth.ite no (const none))).of_enc_eq ?_
  rintro ⟨a,b⟩
  rcases a with _ | a
  · rcases b with _ | b
    · rfl
    · cases b <;> rfl
  · rcases b with _ | b
    · cases a <;> rfl
    · cases a <;> cases b <;> rfl

private theorem try_pivot_poly :
    ComputableInPolyTime (fun p : Prepared × Nat => tryPivot p.1 p.2) (encPair D N) Reply := by
  let d := fst D N
  let x := source_poly.comp (snd D N)
  let each (b : Bool) := check_poly.comp (d.prod (x.prod (const b)))
  exact unite_poly.comp ((each false).prod (each true))

private theorem pivots_poly : ComputableInPolyTime pivots Ps (encList N) := by
  have row : ComputableInPolyTime (fun p : HeadBudget.Packet => [p.1.1.1,p.1.2.1]) P (encList N) := by fun_prop
  have flat := (flatten N).comp (ComputableInPolyTime.map row)
  have allHeads : ComputableInPolyTime (fun ps : List HeadBudget.Packet => ps.flatMap fun p => [p.1.1.1,p.1.2.1])
      Ps (encList N) := by
    simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using flat
  exact cons' (const 0) allHeads

theorem solve_poly : ComputableInPolyTime solve I Reply := by
  have choices := pivots_poly.comp (fst Ps C)
  let T := encPair (encList N) D
  have feed : ComputableInPolyTime
      (fun p : (List Nat × Prepared) × Nat => (p.1.2,p.2)) (encPair T N) (encPair D N) := by
    let data := (snd (encList N) D).comp (fst T N)
    exact data.prod (snd T N)
  have run := try_pivot_poly.comp feed
  have visit : ComputableInPolyTime
      (fun p : (List Nat × Prepared) × Nat => tryPivot p.1.2 p.2) (encPair T N) Reply :=
    run
  have scan := findSome_poly (encA := N) (encC := T) (encO := B)
    (offer := fun (q : List Nat × Prepared) v => tryPivot q.2 v) (fst (encList N) D) visit
  exact (narrow_poly.comp (snd Ps C)).ite (scan.comp (choices.prod prepare_poly)) (const none)

def solveAnchored (g : HeadBudget.Graph) (ctx : CNF Nat) : Bool :=
  (solve (HeadBudget.allocate g,ctx)).getD false

theorem solve_anchored_poly :
    ComputableInPolyTime (fun q : HeadBudget.Graph × CNF Nat => solveAnchored q.1 q.2)
      (encPair encGraph C) B := by
  have assembled := (HeadBudget.allocate_poly.comp (fst encGraph C)).prod (snd encGraph C)
  exact optionGetDWithInput (solve_poly.comp assembled) (const false)

theorem solve_anchored_exact (g : HeadBudget.Graph) {ctx : CNF Nat} (wide : narrow ctx = true) :
    solveAnchored g ctx = true ↔
      ∃ a,Native.Holds (HeadBudget.compileAnchored g) a ∧ ctx.eval a = true := by
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp (anchored_has_verdict g wide)
  rw [solveAnchored,found,Option.getD_some,solve_exact found]
  unfold Feasible Model board Native.Holds HeadBudget.compileAnchored
  simp only [CNF.eval_append,Bool.and_eq_true]
  tauto

theorem prepare_time : ComputableInPolyTime prepare I D := prepare_poly

theorem pivot_time : ComputableInPolyTime pivots Ps (encList N) := pivots_poly

theorem plan_time :
    ComputableInPolyTime (fun p : Phase × List HeadBudget.Packet => plan p.1 p.2)
      (encPair F Ps) (encOption Ms) := plan_poly

theorem substitution_time :
    ComputableInPolyTime (fun p : (Literal Nat × List ChoiceBits) × Nat => substitution p.1.1 p.1.2 p.2)
      (encPair E N) L := substitution_poly

theorem reduced_board_time :
    ComputableInPolyTime (fun p : ((Literal Nat × List ChoiceBits) × CNF Nat) =>
      [[p.1.1]] ++ p.2.map (fun c => c.map (SignedPropagationSubstitution.rename (substitution p.1.1 p.1.2))))
      (encPair E C) C := reduced_board_poly

private def twoGates : List HeadBudget.Packet :=
  [(((0,true),(1,true)),[]),(((2,true),(3,true)),[])]

private def aliasContext (shared : Bool) : CNF Nat :=
  let relay := if shared then 8 else 12
  [[(0,false),(8,false)],[(8,true),(0,true)],
    [(relay,true),(4,true)],[(4,false),(relay,false)]]

theorem signed_alias_controls :
    solve (twoGates,aliasContext true) = some true ∧ solve (twoGates,aliasContext false) = none := by
  decide +kernel

private def auxContext (b : Bool) : Input :=
  ([(((0,true),(1,true)),[])],[[(0,false)],[(3,b)]])

theorem auxiliary_controls :
    solve (auxContext false) = some true ∧ solve (auxContext true) = some false := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
