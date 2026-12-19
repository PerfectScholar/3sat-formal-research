import ResidualSemanticSupportPinnedMatching
import ResidualSemanticSupportChoiceLearningNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Charge recognition of the class relation, construction of the matrix, and matching. -/
namespace CanonicalResidual.SemanticSupport.ChoiceMatching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth

set_option maxHeartbeats 800000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev V := encPair encUnary BatchBinary.encLit
private abbrev Vs := encList V
private abbrev Rs := encList Vs
private abbrev M := encPair Rs Vs
private abbrev D := encPair R encUnary
private abbrev Ds := encList D
private abbrev T := encPair V V
private abbrev Ts := encList T
private abbrev N := encUnary
private abbrev P := encPair (encPair C V) V

private theorem cell_poly : ComputableInPolyTime (fun p : (Lists × List Choice) × (Nat × Nat) =>
    cell p.1 p.2.1 p.2.2) (encPair M (encPair N N)) encBool := by
  let input := fst M (encPair N N)
  let pos := snd M (encPair N N)
  let rows := input.fst'
  let cols := input.snd'
  have realRow := unary_lt' pos.fst' ((length_list Vs).comp rows)
  have realCol := unary_lt' pos.snd' ((length_list V).comp cols)
  have available := listGetDWithInput rows pos.fst' ([] : List Choice)
  have color := listGetDWithInput cols pos.snd' ((0,0,false) : Choice)
  have result := realRow.ite (bool_and' realCol (contains available color)) (const true)
  exact result.of_enc_eq (fun _ => by simp only [cell,decide_eq_true_eq,Function.comp_apply])

theorem word_poly : ComputableInPolyTime word M encBits := by
  let K := encPair M N
  have dimensionPoly : ComputableInPolyTime dimension M N :=
    unary_add' ((length_list Vs).comp (fst Rs Vs)) ((length_list V).comp (snd Rs Vs))
  let size := snd M N
  let first := fst K N
  let atPos := snd K N
  let n := first.snd'
  have rows := unary_range' (unary_mul' size size)
  have each := cell_poly.comp (first.fst'.prod ((unary_div' atPos n).prod (unary_mod' atPos n)))
  have program := mapToBitsWithInput (f := fun (p : (Lists × List Choice) × Nat) k => cell p.1 (k/p.2) (k%p.2)) rows each
  exact (program.comp (id'.prod dimensionPoly)).of_enc_eq (fun _ => rfl)

theorem decideMatch_poly : ComputableInPolyTime decideMatch Rs encBool := by
  have cols : ComputableInPolyTime palette Rs Vs := (AutarkyProfile.dedup_poly V).comp (flatten V)
  have input : ComputableInPolyTime (fun rows : Lists => (rows,palette rows)) Rs M := id'.prod cols
  have tooFew := unary_lt' ((length_list V).comp (snd Rs Vs)) ((length_list Vs).comp (fst Rs Vs))
  have matrix := BipartitePerfectMatching.computableInPolyTime_decider.comp word_poly
  apply ((tooFew.ite (const false) matrix).comp input).of_enc_eq
  intro rows
  simp only [decideMatch,Function.comp_apply,decide_eq_true_eq]

namespace Relations

variable {α : Type} {enc : α ↪ List Bool} {compat : α → Choice → Choice → Bool}

private abbrev Access (enc : α ↪ List Bool) := encPair (encPair enc V) V
abbrev Readable (enc : α ↪ List Bool) (compat : α → Choice → Choice → Bool) :=
  ComputableInPolyTime (fun p : (α × Choice) × Choice => compat p.1.1 p.1.2 p.2) (Access enc) encBool

theorem conflict_poly (read : Readable enc compat) : ComputableInPolyTime (fun p : (α × Choice) × Choice => conflict (compat p.1.1) p.1.2 p.2) (Access enc) encBool := by
  let data := fst (encPair enc V) V
  let a := data.snd'
  let b := snd (encPair enc V) V
  have apart := bool_not.comp (beq a.fst' b.fst')
  have comp := read
  exact bool_and' apart (bool_not.comp comp)

private theorem label_poly (read : Readable enc compat) : ComputableInPolyTime (fun p : (α × List Choice) × Choice => label (compat p.1.1) p.1.2 p.2)
    (encPair (encPair enc Vs) V) V := by
  let K := encPair enc Vs
  let Q := encPair K V
  let U := encPair Q V
  let outer := fst Q V
  let table := outer.fst'.fst'
  let a := outer.snd'
  let b := snd Q V
  let part := fst U V
  let mid := snd U V
  let left := (table.comp part).prod (a.comp part)
  let right := (table.comp part).prod mid
  have first := (conflict_poly read).comp (left.prod mid)
  have second := (conflict_poly read).comp (right.prod (b.comp part))
  have two := anyWithInput (test := fun (x : ((α × List Choice) × Choice) × Choice) m =>
    conflict (compat x.1.1.1) x.1.2 m && conflict (compat x.1.1.1) m x.2) outer.fst'.snd' (bool_and' first second)
  have direct := (conflict_poly read).comp ((table.prod a).prod b)
  have close := bool_or' (bool_or' (beq a b) direct) two
  have found := findWithInput (test := fun (x : (α × List Choice) × Choice) b => near (compat x.1.1) x.1.2 x.2 b)
    (fst K V).snd' close
  exact optionGetDWithInput found (snd K V)

theorem tags_poly (read : Readable enc compat) : ComputableInPolyTime (fun p : α × List Choice => tags (compat p.1) p.2)
    (encPair enc Vs) Ts := by
  let K := encPair enc Vs
  exact mapWithInput (f := fun (p : α × List Choice) a => (a,label (compat p.1) p.2 a))
    (snd enc Vs) ((snd K V).prod (label_poly read))

theorem verified_poly (read : Readable enc compat) : ComputableInPolyTime (fun p : α × List Tag => verified (compat p.1) p.2)
    (encPair enc Ts) encBool := by
  let K := encPair enc Ts
  let Q := encPair K T
  let part := fst Q T
  let a := part.snd'
  let b := snd Q T
  have sameRow := beq a.fst'.fst' b.fst'.fst'
  have comp := read.comp ((part.fst'.fst'.prod a.fst').prod b.fst')
  have unequal := bool_not.comp (beq a.snd' b.snd')
  have test := bool_or' sameRow (beq comp unequal)
  have each := allWithInput (test := fun (p : (α × List Tag) × Tag) b => checkPair (compat p.1.1) p.2 b)
    (fst K T).snd' test
  exact allWithInput (test := fun (p : α × List Tag) a => p.2.all (checkPair (compat p.1) a)) (snd enc Ts) each

end Relations

private theorem table_readable : Relations.Readable C (fun t a b => ChoicePath.compatible t a.2 b.2) := by
  let f := fst (encPair C V) V
  let b := snd (encPair C V) V
  exact ChoicePath.compatible_poly.comp (f.fst'.prod (f.snd'.snd'.prod b.snd'))

theorem conflict_poly : ComputableInPolyTime (fun p : (CNF Nat × Choice) × Choice => conflict p.1.1 p.1.2 p.2) P encBool :=
  Relations.conflict_poly table_readable

theorem tags_poly : ComputableInPolyTime (fun p : CNF Nat × List Choice => tags p.1 p.2) (encPair C Vs) Ts :=
  Relations.tags_poly table_readable

theorem verified_poly : ComputableInPolyTime (fun p : CNF Nat × List Tag => verified p.1 p.2)
    (encPair C Ts) encBool := Relations.verified_poly table_readable

theorem rowColors_poly : ComputableInPolyTime (fun p : List Tag × ChoicePair.Domain => rowColors p.1 p.2)
    (encPair Ts D) Vs := by
  let K := encPair Ts D
  let wanted := (fst K T).snd'.snd'
  let offer := (snd K T).fst'.fst'
  have filtered := filterWithInput (test := fun (p : List Tag × ChoicePair.Domain) t => t.1.1 == p.2.2)
    (fst Ts D) (beq offer wanted)
  exact (map (snd V V)).comp filtered

theorem lists_poly : ComputableInPolyTime (fun p : List Tag × List ChoicePair.Domain => lists p.1 p.2)
    (encPair Ts Ds) Rs :=
  mapWithInput (f := fun (p : List Tag × List ChoicePair.Domain) d => rowColors p.1 d) (snd Ts Ds)
    (rowColors_poly.comp ((fst (encPair Ts Ds) D).fst'.prod (snd (encPair Ts Ds) D)))

theorem checked_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => checked p.1 p.2)
    (encPair C C) (encOption Rs) := by
  let ds := snd C Ds
  let table := fst C Ds
  have tagged := tags_poly.comp (table.prod (ChoicePair.options_poly.comp ds))
  have pack := table.prod (ds.prod tagged)
  let old := fst C (encPair Ds Ts)
  let fields := snd C (encPair Ds Ts)
  have gate := verified_poly.comp (old.prod fields.snd')
  have success := (optionSome Rs).comp (lists_poly.comp (fields.snd'.prod fields.fst'))
  have build := (gate.ite success (const none)).comp pack
  have run := build.comp ((fst C C).prod ((zipIdx R).comp (snd C C)))
  exact run.of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => attempt p.1 p.2)
    (encPair C C) (encOption encBool) :=
  optionMapWithInput (f := fun (_ : CNF Nat × CNF Nat) x => decideMatch x) checked_poly
    (decideMatch_poly.comp (snd (encPair C C) Rs))

end CanonicalResidual.SemanticSupport.ChoiceMatching

namespace CanonicalResidual.SemanticSupport.PinnedMatching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth

set_option maxHeartbeats 750000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C R
private abbrev I := encPair Q C
private abbrev K := encPair C C
private abbrev O := encOption encBool

private theorem selectWith_poly {matcher : CNF Nat → CNF Nat → Option Bool}
    (compute : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => matcher p.1 p.2) K O) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat =>
    match matcher p.1 p.2 with
    | some yes => some (!yes)
    | none => ChoiceHelly.run p.1 p.2) K O := by
  have program := optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) yes => some (!yes))
    compute ChoiceHelly.run_poly ((optionSome encBool).comp (bool_not.comp (snd K encBool)))
  apply program.of_enc_eq
  intro p
  cases matcher p.1 p.2 <;> rfl

theorem runWith_poly {matcher : CNF Nat → CNF Nat → Option Bool}
    (compute : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => matcher p.1 p.2) K O) :
    ComputableInPolyTime (fun p : ChoicePath.Query × CNF Nat => runWith matcher p.1.1 p.1.2 p.2) I O := by
  let q := fst Q C
  have blocked := BinaryAffine.blocked_poly.comp q
  have processed := (selectWith_poly compute).comp (q.fst'.prod PinnedChoices.trim_poly)
  exact blocked.ite (const (some true)) processed

theorem run_poly : ComputableInPolyTime (fun p : ChoicePath.Query × CNF Nat => run p.1.1 p.1.2 p.2) I O :=
  runWith_poly ChoiceMatching.attempt_poly

theorem probeWith_poly {matcher : CNF Nat → CNF Nat → Option Bool}
    (compute : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => matcher p.1 p.2) K O) :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => probeWith matcher p.1 p.2) Q O := by
  have context := ChoiceLearning.context_poly.comp (fst C R)
  have input := context.prod (snd C R)
  let ctx := fst K R
  have layout := (ctx.fst'.prod (snd K R)).prod ctx.snd'
  exact ((runWith_poly compute).comp (layout.comp input)).of_enc_eq (fun _ => rfl)

theorem probe_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => probe p.1 p.2) Q O :=
  probeWith_poly ChoiceMatching.attempt_poly

theorem solveWith_poly {matcher : CNF Nat → CNF Nat → Option Bool}
    (compute : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => matcher p.1 p.2) K O) (k : Nat) :
    ComputableInPolyTime (solveWith matcher k) C O := by
  have packing := (ChoiceLearning.saturate_poly k).prod (const (encOut := R) ([] : Clause Nat))
  have program := optionMapWithInput (f := fun (_ : CNF Nat) b => !b) ((probeWith_poly compute).comp packing)
    (bool_not.comp (snd C encBool))
  exact program.of_enc_eq (fun _ => rfl)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O := solveWith_poly ChoiceMatching.attempt_poly k

end CanonicalResidual.SemanticSupport.PinnedMatching
