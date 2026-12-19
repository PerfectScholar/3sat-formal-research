import ResidualPhaseChoiceHellyLocal
import ResidualPhaseChoiceHellyNative
import ResidualPhaseChoicePairFixture

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Local

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ChoicePair (Domain Choice Relation State Model)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R encUnary
private abbrev G := encList D
private abbrev V := encPair encUnary L
private abbrev W := encPair (encPair V V) V
private abbrev T := encList (encPair V V)
private abbrev S := encPair G T
private abbrev Q := encPair T D
private abbrev P := encPair S D
private abbrev Data := (Relation × Domain) × List Choice
private abbrev X := encPair Q (encList V)

theorem nearOptions_bound {s : State} {r : Domain} (wide : ∀ d ∈ s.1,d.1.length ≤ 3) :
    (nearOptions s r).length ≤ 3 * (ChoicePair.neighbors s.2 r (ChoicePair.others s.1 r)).length :=
  ChoicePair.options_count (fun d hd => wide d (List.mem_filter.mp (List.mem_filter.mp hd).1).1)

theorem degreeThree_scan_bound {s : State} {r : Domain} (wide : ∀ d ∈ s.1,d.1.length ≤ 3)
    (degree : (ChoicePair.neighbors s.2 r (ChoicePair.others s.1 r)).length ≤ 3) :
    (nearOptions s r).length ^ 3 ≤ 729 := by
  have count := nearOptions_bound (r := r) wide
  exact (Nat.pow_le_pow_left (show (nearOptions s r).length ≤ 9 by omega) 3).trans (by decide)

private theorem keptPair_poly : ComputableInPolyTime (fun p : (Relation × Domain) × (Choice × Choice) =>
    keptPair p.1.1 p.1.2 p.2.1 p.2.2) (encPair Q (encPair V V)) encBool :=
  bool_and' (ChoicePair.allowed_poly.comp ((fst Q (encPair V V)).fst'.prod (snd Q (encPair V V))))
    ChoicePair.joint_poly

private theorem obstruction_poly :
    ComputableInPolyTime (fun p : (Relation × Domain) × (Choice × Choice) × Choice =>
      obstruction p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) (encPair Q W) encBool := by
  let ctx := fst Q W
  let q := snd Q W
  let a := q.fst'.fst'
  let b := q.fst'.snd'
  let c := q.snd'
  have ab := keptPair_poly.comp (ctx.prod (a.prod b))
  have ac := keptPair_poly.comp (ctx.prod (a.prod c))
  have bc := keptPair_poly.comp (ctx.prod (b.prod c))
  have other := bool_and' (bool_and' (bne a.fst' b.fst') (bne a.fst' c.fst')) (bne b.fst' c.fst')
  have pairs := bool_and' (bool_and' (bool_and' other ab) ac) bc
  exact bool_and' pairs (bool_not.comp ChoiceHelly.commonThree_poly)

theorem scan_poly : ComputableInPolyTime (fun p : Data => scan p.1.1 p.1.2 p.2) X encBool := by
  let I := encPair X V
  let J := encPair I V
  let data := (fst J V).fst'.fst'
  let a := (fst J V).fst'.snd'
  let b := (fst J V).snd'
  let c := snd J V
  have test := obstruction_poly.comp (data.fst'.prod ((a.prod b).prod c))
  have third := anyWithInput (test := fun (p : (Data × Choice) × Choice) c =>
    obstruction p.1.1.1.1 p.1.1.1.2 p.1.2 p.2 c)
    (fst I V).fst'.snd' test
  have second := anyWithInput (test := fun (p : Data × Choice) b =>
    p.1.2.any (obstruction p.1.1.1 p.1.1.2 p.2 b))
    (fst X V).snd' third
  exact anyWithInput (test := fun (p : Data) a => p.2.any fun b => p.2.any (obstruction p.1.1 p.1.2 a b))
    (snd Q (encList V)) second

theorem nearOptions_poly : ComputableInPolyTime (fun p : State × Domain => nearOptions p.1 p.2)
    P (encList V) := by
  let s := fst S D
  let r := snd S D
  have others := ChoicePair.others_poly.comp (s.fst'.prod r)
  exact ChoicePair.options_poly.comp
    (ChoicePair.neighbors_poly.comp ((s.snd'.prod r).prod others))

theorem badLocal_poly :
    ComputableInPolyTime (fun p : State × Domain => badLocal p.1 p.2) P encBool := by
  exact scan_poly.comp (((fst S D).snd'.prod (snd S D)).prod nearOptions_poly)

private theorem eligible_poly : ComputableInPolyTime (fun p : State × Domain => eligible p.1 p.2) P encBool :=
  bool_and' (unary_le' ((length_list L).comp (snd S D).fst') (const 3)) (bool_not.comp badLocal_poly)

theorem advance_poly : ComputableInPolyTime advance S S := by
  have found : ComputableInPolyTime pick S (encOption D) := findWithInput (fst G T) eligible_poly
  have work := optionElimWithInput (body := project) found id' ChoiceHelly.project_poly
  exact (ChoicePair.emptyDomain_poly.ite id' work).of_enc_eq (fun s => by cases h : pick s <;> simp [advance,h])

theorem sweep_poly : ComputableInPolyTime sweep S S := by
  have fuel := (length_list D).comp (fst G T)
  have bits (s : State) : (S (advance s)).length ≤ (S s).length := by
    rw [advance_eq]
    exact ChoiceHelly.advance_bits s
  exact (iterate_spec fuel id' advance_poly (fun s _ t => (S t).length ≤ (S s).length)
    (fun _ => le_rfl) (fun _ _ t _ h => (bits t).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

def finish (s : State) : Option Bool :=
  match ChoicePair.decideResidual s with
  | some result => some result
  | none => ChoicePair.decideResidual (sweep s)

theorem finish_exact {s : State} (unique : ChoicePair.Unique s) {b : Bool} (out : finish s = some b) :
    b = true ↔ ¬ Model s := by
  cases easy : ChoicePair.decideResidual s with
  | none => exact (ChoicePair.residual_exact (by simpa [finish,easy] using out)).trans (not_congr (sweep_exact unique))
  | some c => exact ChoicePair.residual_exact (easy.trans (by simpa [finish,easy] using out))

private theorem finish_poly : ComputableInPolyTime finish S (encOption encBool) := by
  have simple := ChoicePair.decideResidual_poly
  have carry := (optionSome encBool).comp (snd S encBool)
  exact (optionElimWithInput (body := fun (_ : State) b => some b) simple (simple.comp sweep_poly) carry).of_enc_eq
    (fun s => by cases h : ChoicePair.decideResidual s <;> simp [finish,h])

def run (table : CNF Nat) (rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true
  else finish (ChoicePair.sweep (ChoicePair.start table rows))

theorem run_congr {left right : CNF Nat} {alphabet : List (Literal Nat)} {rows : CNF Nat}
    (scope : ChoiceLeaf.Within alphabet rows)
    (same : ∀ pins : List (Literal Nat),pins.length ≤ 2 → pins ⊆ alphabet →
      BinaryAffine.blocked left pins = BinaryAffine.blocked right pins) : run left rows = run right rows := by
  rw [run,run,same [] (Nat.zero_le _) (List.nil_subset _),ChoicePair.start_congr scope same]

theorem run_exact {base : CNF Nat} (thin : ∀ r ∈ base,r.length ≤ 2)
    {rows : CNF Nat}
    {alphabet : List (Literal Nat)} (scope : ChoiceLeaf.Scoped alphabet rows) {b : Bool}
    (out : run (BinaryAffine.summary base alphabet) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base alphabet
  let initial := ChoicePair.start table rows
  have distinct : ChoicePair.Unique initial := ChoicePair.start_unique table rows
  have final : ChoicePair.Unique (ChoicePair.sweep initial) := by
    have it (n : Nat) : ChoicePair.Unique (ChoicePair.advance^[n] initial) := by
      induction n with
      | zero => exact distinct
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (ChoicePair.advance_exact ih).1
    exact it initial.1.length
  by_cases cannot : BinaryAffine.blocked table [] = true
  · have bit : true = b := Option.some.inj (by simpa only [run,show BinaryAffine.blocked (BinaryAffine.summary base alphabet) [] = true from cannot,ite_true] using out)
    subst b
    have empty := (BinaryAffine.summary_blocks_iff thin (names := alphabet) (pins := []) (by simp)).mp cannot
    exact ⟨fun _ ⟨a,live,_⟩ => empty ⟨a,live,by simp [BoundaryStates.Fits]⟩,fun _ => rfl⟩
  · have can := (ChoicePath.unblocked_iff thin (names := alphabet) (pins := []) (by simp)).mp (Bool.eq_false_iff.mpr cannot)
    obtain ⟨a,baseModel,_⟩ := can
    have reduced : finish (ChoicePair.sweep initial) = some b := by
      change (if BinaryAffine.blocked table [] then some true else finish (ChoicePair.sweep initial)) = some b at out
      rwa [ite_eq_right cannot] at out
    exact (finish_exact final reduced).trans (not_congr
      ((ChoicePair.sweep_exact distinct).trans (ChoicePair.start_exact thin ⟨a,baseModel⟩ scope)))

theorem run_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => run p.1 p.2)
    (encPair C C) (encOption encBool) := by
  have blocked := BinaryAffine.blocked_poly.comp ((fst C C).prod (const (encOut := R) ([] : Clause Nat)))
  exact blocked.ite (const (some true)) (finish_poly.comp (ChoicePair.sweep_poly.comp ChoicePair.start_poly))

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Local
