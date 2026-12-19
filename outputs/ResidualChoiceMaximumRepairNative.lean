import ResidualChoiceMaximumRepairTargets
import ResidualChoiceHallInducedNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev V := encVertex
private abbrev R := encList V
private abbrev L := encOptionLabel
private abbrev C := encSum encNat V
private abbrev M := encPair encUnary L
private abbrev T := encTargets L
private abbrev EC := encPair encUnary BatchBinary.encLit
private abbrev Row := encList EC
private abbrev Indexed := encPair R encUnary

theorem attaches_poly : ComputableInPolyTime
    (fun z : (Input × List Vertex) × Mark => attaches z.1.1 z.1.2 z.2)
    (encPair (encPair Q R) M) encBool := by
  let state := encPair (encPair Q R) M
  let ctx := fst state L
  let t := ctx.snd'.snd'
  let x := snd state L
  have safe := bool_not.comp (blocked_poly.comp (ctx.fst'.fst'.prod (x.fst'.prod t.fst')))
  exact anyWithInput (test := fun (z : (Input × List Vertex) × Mark) (x : OptionLabel) => (x.2 == z.2.2.2) && !blocked z.1.1 x.1 z.2.2.1)
    (menu_poly.comp (fst (encPair Q R) M))
    (bool_and' (beq x.snd' t.snd') safe)

private theorem repairRow_poly : ComputableInPolyTime
    (fun z : (Input × Targets OptionLabel) × (List Vertex × Nat) => repairRow z.1.1 z.1.2 z.2)
    (encPair (encPair Q T) Indexed) Row := by
  let data := fst (encPair Q T) Indexed
  let row := snd (encPair Q T) Indexed
  have ids := (ComputableInPolyTime.map (fst encUnary L)).comp data.snd'
  have own := contains ids row.snd'
  have pin := cons' (ticket_poly.comp row.snd') (const [])
  let full := encPair (encPair Q T) Indexed
  let ctx := fst full M
  have test := attaches_poly.comp
    ((ctx.fst'.fst'.prod ctx.snd'.fst').prod (snd full M))
  have filtered := filterWithInput
    (test := fun (z : (Input × Targets OptionLabel) × (List Vertex × Nat)) (t : Mark) => attaches z.1.1 z.2.1 t) data.snd' test
  have offers := (ComputableInPolyTime.map (code_poly.comp ((snd encUnary L).snd'))).comp filtered
  exact own.ite pin offers

theorem board_poly : ComputableInPolyTime (fun z : Input × Targets OptionLabel => board z.1 z.2)
    (encPair Q T) (encList Row) := by
  have indexed := (zipIdx R).comp (fst Q T).fst'.fst'
  exact mapWithInput (f := fun z r => repairRow z.1 z.2 r) indexed repairRow_poly

theorem check_poly : ComputableInPolyTime (fun z : Input × Targets OptionLabel => check z.1 z.2)
    (encPair Q T) encBool := SemanticSupport.ChoiceMatching.decideMatch_poly.comp board_poly

theorem verifyTargets_poly :
    ComputableInPolyTime (fun z : Input × Targets OptionLabel => verifyTargets z.1 z.2)
      (encPair Q T) encBool := by
  let targets := snd Q T
  have rows := (ComputableInPolyTime.map (fst encUnary L)).comp targets
  have keys := (ComputableInPolyTime.map ((snd encUnary L).snd')).comp targets
  let arguments := (marked_poly.comp (fst Q T)).prod targets
  have run := allWith (test := fun (z : Targets OptionLabel × Mark) => z.1.contains z.2)
    (contains (fst T M) (snd T M)) (fst T T) (snd T T)
  have all := run.comp arguments
  exact bool_and' (bool_and' ((distinct_poly encUnary).comp rows) ((distinct_poly C).comp keys)) all

theorem verifyMaximum_poly :
    ComputableInPolyTime (fun z : Input × Targets OptionLabel => verifyMaximum z.1 z.2)
      (encPair Q T) encBool := by
  let input := fst Q T
  let targets := snd Q T
  have n := (length_list R).comp input.fst'.fst'
  have measure := measure_query_poly.comp (input.prod n)
  have requested := (optionSome encUnary).comp (unary_sub' n ((length_list M).comp targets))
  exact bool_and' verifyTargets_poly (beq measure requested)

theorem localCheck_poly :
    ComputableInPolyTime (fun z : Input × Targets OptionLabel => localCheck z.1 z.2)
      (encPair Q T) encBool := by
  have nonempty : ComputableInPolyTime (fun row : List SemanticSupport.ChoiceMatching.Choice => !row.isEmpty)
      Row encBool := (bool_not.comp (beq (length_list EC) (const 0))).of_enc_eq
        (fun row => by cases row <;> rfl)
  exact allWith (test := fun (z : Bool × List SemanticSupport.ChoiceMatching.Choice) => !z.2.isEmpty)
    (nonempty.comp (snd encBool Row)) (const false) board_poly

theorem certifiesSat_poly :
    ComputableInPolyTime (fun z : Input × Targets OptionLabel => certifiesSat z.1 z.2)
      (encPair Q T) encBool :=
  (verifyMaximum_poly.ite localCheck_poly (const false)).of_enc_eq
    (fun z => by cases h : verifyMaximum z.1 z.2 <;> simp [certifiesSat,h])

set_option maxHeartbeats 600000 in
theorem selector_poly (choose : Input → Targets OptionLabel)
    (cost : ComputableInPolyTime choose Q T) :
    ComputableInPolyTime (fun q => certifiesSat q (choose q)) Q encBool := by
  have copy : ComputableInPolyTime (fun q : Input => q) Q Q := id'
  have paired := ComputableInPolyTime.prod
    (f := fun q : Input => q) (g := choose) copy cost
  exact ComputableInPolyTime.comp'
    (f := fun z : Input × Targets OptionLabel => certifiesSat z.1 z.2)
    (g := fun q : Input => (q,choose q)) certifiesSat_poly paired

theorem P_eq_NP_of_complete_selector (choose : Input → Targets OptionLabel)
    (cost : ComputableInPolyTime choose Q T)
    (finds : ∀ q, Shape q ∧ SeparateRows.Separated q ∧ HallProbe.Induced.CoreOnly q →
      HasTransversal q.1 → certifiesSat q (choose q) = true)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  refine HallProbe.Induced.P_eq_NP_of_core_decider
    (fun q => certifiesSat q (choose q)) (selector_poly choose cost) ?_ enc
  intro q promises
  exact ⟨certifiesSat_sound (q := q) (ts := choose q) promises.1,finds q promises⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair
