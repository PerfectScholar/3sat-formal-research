import ResidualPhaseRelativeBorderPool

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Pool

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev N := encList encNat
private abbrev B := encPair encNat (encPair encNat encNat)
private abbrev I := encPair C B
private abbrev R := encPair B N
private abbrev S := encPair encBool (encPair encBool encBool)
private abbrev H := encPair B S
private abbrev O := encOption encBool
private abbrev Os := encList O
private abbrev E := encPair S O
private abbrev T := encList E
private abbrev Z := encOption C

set_option maxHeartbeats 800000
attribute [local irreducible] HullSplit.solve

private theorem region_poly : ComputableInPolyTime (fun p : CNF Nat × Border => region p.1 p.2) I R :=
  (snd C B).prod Search.query_poly.snd'

private theorem outside_poly : ComputableInPolyTime (fun p : CNF Nat × Border => exterior p.1 p.2) I C :=
  TwoTerminal.outsideRows_poly.comp ((fst C B).prod region_poly.snd')

private theorem feasible_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Border) × Phase => feasible p.1.1 p.1.2 p.2) (encPair I S) encBool :=
  evalTable_poly.comp (((fst I S).snd'.prod (snd I S)).prod (outside_poly.comp (fst I S)))

theorem formulas_poly : ComputableInPolyTime (fun p : CNF Nat × Border => formulas p.1 p.2) I Cs := by
  have sub := TwoTerminal.localRows_poly.comp ((fst I N).fst'.prod (snd I N))
  exact mapWithInput (f := fun (p : CNF Nat × Border) names => TwoTerminal.localRows p.1 names)
    Search.interiors_poly sub

private theorem meet_poly : ComputableInPolyTime HullSplit.meet Os O := by
  have no := contains (id' (encIn := Os)) (const (some false))
  have yes := allWithInput (test := fun (_ : List (Option Bool)) z => z == some true) id'
    (beq (snd Os O) (const (some true)))
  exact no.ite (const (some false)) (yes.ite (const (some true)) (const none))

theorem entry_poly : ComputableInPolyTime (fun p : (Border × Phase) × List (CNF Nat) => entry p.1.1 p.1.2 p.2)
    (encPair H Cs) O := by
  let input := encPair H Cs
  let pair := (snd input C).prod (fst input C).fst'
  have all := mapWithInput (f := fun (p : (Border × Phase) × List (CNF Nat)) g => HullSplit.solve (pin g p.1.1 p.1.2))
    (snd H Cs) (HullSplit.solve_poly.comp (pin_poly.comp pair))
  exact meet_poly.comp all

attribute [local irreducible] entry formulas feasible

private theorem answersUsing_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Border) × List (CNF Nat) => answersUsing p.1.1 p.1.2 p.2)
      (encPair I Cs) T := by
  let args := encPair I Cs
  let parent := fst args S
  let phase := snd args S
  have test := feasible_poly.comp (parent.fst'.prod phase)
  have reachable := filterWithInput (test := fun (p : (CNF Nat × Border) × List (CNF Nat)) s => feasible p.1.1 p.1.2 s)
    (const (encIn := args) (encOut := encList S) phases) test
  have one : ComputableInPolyTime (fun p : ((CNF Nat × Border) × List (CNF Nat)) × Phase =>
      (p.2,entry p.1.1.2 p.2 p.1.2)) (encPair args S) E :=
    phase.prod (entry_poly.comp ((parent.fst'.snd'.prod phase).prod parent.snd'))
  have table := mapWithInput (f := fun (p : (CNF Nat × Border) × List (CNF Nat)) s => (s,entry p.1.2 s p.2))
    reachable one
  exact table.of_enc_eq (fun _ => rfl)

theorem answers_poly : ComputableInPolyTime (fun p : CNF Nat × Border => answers p.1 p.2) I T :=
  (answersUsing_poly.comp (id'.prod formulas_poly)).of_enc_eq (fun _ => rfl)

private theorem verdict_poly : ComputableInPolyTime verdict Os O := by
  have yes := contains (id' (encIn := Os)) (const (some true))
  have no := allWithInput (test := fun (_ : List (Option Bool)) z => z == some false) id'
    (beq (snd Os O) (const (some false)))
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

theorem decideAt_poly : ComputableInPolyTime (fun p : CNF Nat × Border => decideAt p.1 p.2) I O :=
  verdict_poly.comp ((ComputableInPolyTime.map (snd S O)).comp answers_poly)

private theorem firstSome_poly {A : Type} (enc : A ↪ List Bool) :
    ComputableInPolyTime (fun xs : List (Option A) => (xs.find? Option.isSome).join)
      (encList (encOption enc)) (encOption enc) := by
  let opt := encOption enc
  let list := encList opt
  have found := findWithInput (test := fun (_ : List (Option A)) v => v.isSome) id' (optionIsSome (snd list opt))
  have run := optionElimWithInput (body := fun (_ : List (Option A)) a => a) found (const none) (snd list opt)
  apply run.of_enc_eq
  intro f
  change opt ((f.find? Option.isSome).join) = opt ((f.find? Option.isSome).elim none id)
  cases f.find? Option.isSome <;> rfl

theorem solve_poly : ComputableInPolyTime solve C O :=
  (firstSome_poly encBool).comp (mapWithInput (f := decideAt) Search.borders_poly decideAt_poly)

theorem solveAfterSearch_poly : ComputableInPolyTime solveAfterSearch C O := by
  have choose := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    HullSplit.solve_poly solve_poly ((optionSome encBool).comp (snd C encBool))
  apply (choose.comp Search.run_poly).of_enc_eq
  intro f
  cases h : HullSplit.solve (Search.run f) <;> simp [solveAfterSearch,Function.comp_apply,h]

theorem minimum_poly : ComputableInPolyTime (fun p : CNF Nat × Border => minimum p.1 p.2) I Z :=
  Minimum.choose_poly.comp ((snd C B).prod answers_poly)

theorem reduce_poly : ComputableInPolyTime (fun p : CNF Nat × Border => reduce p.1 p.2) I Z := by
  let request := fst I C
  have capped := Minimum.cap_poly.comp ((request.fst'.prod (region_poly.comp request)).prod (snd I C))
  have run := optionElimWithInput (body := fun (p : CNF Nat × Border) g => Minimum.cap p.1 (region p.1 p.2) g)
    minimum_poly (const none) capped
  apply run.of_enc_eq
  rintro ⟨f,b⟩
  cases h : minimum f b <;> simp [reduce,h]

theorem detect_poly : ComputableInPolyTime detect C Z :=
  (firstSome_poly C).comp (mapWithInput (f := reduce) Search.borders_poly reduce_poly)

end CanonicalResidual.ProjectionWidth.RelativeBorder.Pool
