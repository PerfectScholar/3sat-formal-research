import ResidualPhaseRelativeBorderMinimum

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Minimum

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev B := encPair encNat (encPair encNat encNat)
private abbrev S := encPair encBool (encPair encBool encBool)
private abbrev M := encList S
private abbrev O := encOption C
private abbrev E := encPair M O
private abbrev T := encList E
private abbrev A := encPair S (encOption encBool)
private abbrev F := encList A
private abbrev Q := encPair B (encList encNat)
private abbrev I := encPair C Q

set_option maxHeartbeats 1600000
attribute [local irreducible] masks initial

private theorem get_poly : ComputableInPolyTime (fun p : Table × Mask => get p.1 p.2) (encPair T M) O := by
  let J := encPair T M
  let arg := fst J E
  have found := findWithInput (test := fun (p : Table × Mask) item => item.1 == p.2)
    (fst T M) (beq (snd J E).fst' arg.snd')
  have run := optionElimWithInput (body := fun (_ : Table × Mask) entry => entry.2)
    found (const none) (snd J E).snd'
  apply run.of_enc_eq
  rintro ⟨t,ns⟩
  cases h : t.find? (fun entry => entry.1 == ns) <;> simp [get,h]

private theorem better_poly :
    ComputableInPolyTime (fun p : Option (CNF Nat) × Option (CNF Nat) => better p.1 p.2) (encPair O O) O := by
  let J := encPair O O
  let K := encPair J C
  let left := (fst K C).snd'
  let right := snd K C
  have compare := unary_le' ((encoding_length C).comp left) ((encoding_length C).comp right)
  have choose := ite_decide compare ((optionSome C).comp left) ((optionSome C).comp right)
  have useFirst := optionElimWithInput
    (body := fun (p : (Option (CNF Nat) × Option (CNF Nat)) × CNF Nat) h =>
      if bits p.2 ≤ bits h then some p.2 else some h)
    (fst J C).snd' ((optionSome C).comp (snd J C)) choose
  have run := optionElimWithInput
    (body := fun (p : Option (CNF Nat) × Option (CNF Nat)) g =>
      p.2.elim (some g) (fun h => if bits g ≤ bits h then some g else some h))
    (fst O O) (snd O O) useFirst
  apply run.of_enc_eq
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem residual_poly :
    ComputableInPolyTime (fun p : (Border × Clause Nat) × Mask => residual p.1.1 p.1.2 p.2)
      (encPair (encPair B R) M) M := by
  let J := encPair (encPair B R) M
  let request := (fst J S).fst'
  exact filterWithInput (test := fun (p : (Border × Clause Nat) × Mask) s => evalPhase p.1.1 s p.1.2)
    (snd (encPair B R) M) (evalPhase_poly.comp ((request.fst'.prod (snd J S)).prod request.snd'))

private theorem step_poly :
    ComputableInPolyTime (fun p : Border × (Clause Nat × Table) => step p.1 p.2.1 p.2.2)
      (encPair B (encPair R T)) T := by
  let J := encPair B (encPair R T)
  let K := encPair J M
  let request := fst J M
  let mask := snd J M
  let row := request.snd'.fst'
  let prior := request.snd'.snd'
  have unchanged := get_poly.comp (prior.prod mask)
  have remaining := residual_poly.comp ((request.fst'.prod row).prod mask)
  have previous := get_poly.comp (prior.prod remaining)
  have consRow := cons' (row.comp (fst K C)) (snd K C)
  have added := optionElimWithInput
    (body := fun (p : (Border × (Clause Nat × Table)) × Mask) g => some (p.1.2.1 :: g))
    previous (const none) ((optionSome C).comp consRow)
  have choose := better_poly.comp (unchanged.prod added)
  have cell : ComputableInPolyTime (fun p : (Border × (Clause Nat × Table)) × Mask =>
      (p.2,better (get p.1.2.2 p.2) ((get p.1.2.2 (residual p.1.1 p.1.2.1 p.2)).map (p.1.2.1 :: ·)))) K E := by
    apply (mask.prod choose).of_enc_eq
    intro p
    change E (p.2, better (get p.1.2.2 p.2)
      ((get p.1.2.2 (residual p.1.1 p.1.2.1 p.2)).map (p.1.2.1 :: ·))) =
        E (p.2, better (get p.1.2.2 p.2)
          ((get p.1.2.2 (residual p.1.1 p.1.2.1 p.2)).elim none (fun g => some (p.1.2.1 :: g))))
    cases get p.1.2.2 (residual p.1.1 p.1.2.1 p.2) <;> rfl
  exact mapWithInput (f := fun (p : Border × (Clause Nat × Table)) ns =>
    (ns,better (get p.2.2 ns) ((get p.2.2 (residual p.1 p.2.1 ns)).map (p.2.1 :: ·))))
    (const (encIn := J) (encOut := encList M) masks) cell

private theorem build_poly (fuel : Nat) :
    ComputableInPolyTime (fun p : Border × CNF Nat => build p.1 fuel p.2) (encPair B C) T := by
  induction fuel with
  | zero => exact const initial
  | succ n ih =>
    let J := encPair B C
    let request := fst J R
    have tail := ih.comp (request.fst'.prod ((listTail R).comp request.snd'))
    have advance := step_poly.comp (request.fst'.prod ((snd J R).prod tail))
    have head : ComputableInPolyTime (@List.head? (Clause Nat)) (encList R) (encOption R) :=
      ComputableInPolyTime.head? R
    have run := optionElimWithInput
      (body := fun (p : Border × CNF Nat) r => step p.1 r (build p.1 n p.2.tail))
      (head.comp (snd B C)) (const initial) advance
    apply run.of_enc_eq
    rintro ⟨border,rows⟩
    cases rows <;> rfl

theorem choose_poly : ComputableInPolyTime (fun p : Border × Answers => choose p.1 p.2) (encPair B F) O := by
  let P := encPair B F
  let request := snd B F
  let border := fst B F
  have ready := allWithInput (test := fun (_ : Border × Answers) e => e.2.isSome) request
    (optionIsSome (snd P A).snd')
  have rows := hull_poly.comp (border.prod ((selected_poly true).comp request))
  have table := (build_poly 43).comp (border.prod rows)
  have output := get_poly.comp (table.prod ((selected_poly false).comp request))
  exact ready.ite output (const none)

theorem minimum_poly : ComputableInPolyTime (fun p : CNF Nat × Region => minimum p.1 p.2) I O :=
  choose_poly.comp ((snd C Q).fst'.prod phaseAnswers_poly)

theorem cap_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Region) × CNF Nat => cap p.1.1 p.1.2 p.2) (encPair I C) O := by
  let input := fst I C
  let summary := snd I C
  let region := input.fst'.prod input.snd'.snd'
  have localRows := TwoTerminal.localRows_poly.comp region
  have outside := TwoTerminal.outsideRows_poly.comp region
  have length := encoding_length C
  have fits := unary_le' (length.comp summary) (length.comp localRows)
  exact ite_decide fits ((optionSome C).comp (listAppend' outside summary)) (const none)

theorem reduce_poly : ComputableInPolyTime (fun p : CNF Nat × Region => reduce p.1 p.2) I O := by
  have run := optionElimWithInput (body := fun (p : CNF Nat × Region) g => cap p.1 p.2 g)
    minimum_poly (const none) cap_poly
  apply run.of_enc_eq
  rintro ⟨f,q⟩
  cases h : minimum f q <;> simp [reduce,h]

end CanonicalResidual.ProjectionWidth.RelativeBorder.Minimum
