import ResidualScopeGuardFactorDecision

/-! Charge component discovery, every local conflict scan, and the residual decision. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardFactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query splitRows insideRows outsideRows splitComponents)
open GuardKnockout (Conflicts classify emit)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encList C
private abbrev T := encList (encPair R R)
private abbrev TS := encList T
private abbrev Q := encPair C (encList N)
private abbrev F := encPair C TS
private abbrev OE := encOption E
private abbrev ES := encList OE
private abbrev OC := encOption C
private abbrev O := encOption B

private theorem empty_poly {A : Type} [DecidableEq A] (e : A ↪ List Bool) :
    ComputableInPolyTime (List.isEmpty (α := A)) (encList e) B :=
  (decide_eq' (id' (encIn := encList e)) (const [])).of_enc_eq (fun xs => by cases xs <;> rfl)

theorem plan_poly : ComputableInPolyTime plan Q F := by
  let outerEmpty := (empty_poly L).comp (snd R R)
  have kept : ComputableInPolyTime insideRows T C := (map (fst R R)).comp (filter outerEmpty)
  have exterior : ComputableInPolyTime outsideRows T T := filter (bool_not.comp outerEmpty)
  exact (kept.prod (GuardComponents.splitComponents_poly.comp exterior)).comp GuardComponents.splitRows_poly

private theorem readReport_poly : ComputableInPolyTime readReport OE C := by
  have flatten : ComputableInPolyTime (List.flatten (α := Literal Nat)) C R :=
    (flatMapWithInput (f := fun (_ : CNF Nat) r => r) id' (snd C R)).of_enc_eq
      (fun xs => by simp [List.flatMap_def])
  have alternatives := optionGetDWithInput (id' (encIn := OE)) (const [])
  exact (map flatten).comp alternatives

theorem assemble_poly :
    ComputableInPolyTime (fun p : CNF Nat × Reports => assemble p.1 p.2) (encPair C ES) OC := by
  let input := encPair C ES
  let rs := snd C ES
  let r := snd input OE
  have all := allWithInput (test := fun (_ : CNF Nat × Reports) (entry : Option Conflicts) => entry.isSome)
    rs (optionIsSome r)
  have flat := flatMapWithInput (f := fun (_ : CNF Nat × Reports) (entry : Option Conflicts) => readReport entry)
    rs (readReport_poly.comp r)
  exact all.ite ((optionSome C).comp (listAppend' (fst C ES) flat)) (const none)

theorem compile_poly : ComputableInPolyTime compile Q OC := by
  have jobs := (map GuardKnockout.classify_poly).comp (snd C TS)
  exact (assemble_poly.comp ((fst C TS).prod jobs)).comp plan_poly

private theorem short_poly : ComputableInPolyTime short R B :=
  unary_le' (length_list L) (const 2)

private theorem partition_poly : ComputableInPolyTime (fun f : CNF Nat => (frame f,rest f)) C (encPair C C) :=
  (filter short_poly).prod (filter (bool_not.comp short_poly))

theorem tryWide_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => tryWide p.1 p.2) (encPair C R) B := by
  let f := (fst (encPair C R) L).fst'
  let singleton := cons' (snd (encPair C R) L) (const (encOut := R) [])
  let query := cons' singleton f
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) l => pin p.1 l)
    (snd C R) (TwoSAT.computableInPolyTime_solve.comp query)

set_option maxHeartbeats 650000 in
theorem finish_poly : ComputableInPolyTime finish C O := by
  let frame := fst C C
  let rest := snd C C
  let empty := (empty_poly R).comp rest
  let tailEmpty := (empty_poly R).comp ((listTail R).comp rest)
  let wide := listGetDWithInput rest (const (encOut := U) 0) []
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp frame)
  let one := (optionSome B).comp (tryWide_poly.comp (frame.prod wide))
  exact ((empty.ite binary (tailEmpty.ite one (const none))).comp partition_poly).of_enc_eq (fun _ => rfl)

theorem collect_poly : ComputableInPolyTime collect (encList O) O := by
  let e := encList O
  let o := snd e O
  let no := beq o (const (encOut := O) (some false))
  let yes := beq o (const (encOut := O) (some true))
  have bad := anyWithInput (test := fun (_ : List (Option Bool)) r => r == some false) id' no
  have all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) id' yes
  exact bad.ite (const (some false)) (all.ite (const (some true)) (const none))

theorem finishSeparable_poly : ComputableInPolyTime finishSeparable C O := by
  have tag : ComputableInPolyTime (fun r : Clause Nat => (([],r) : GuardComponents.Row)) R (encPair R R) :=
    (const (encOut := R) []).prod (id' (encIn := R))
  have blocks := GuardComponents.splitComponents_poly.comp (map tag)
  have tests := map (finish_poly.comp (map (snd R R)))
  exact collect_poly.comp (tests.comp blocks)

theorem run_poly : ComputableInPolyTime run Q O := by
  have first := optionElimWithInput (body := fun (_ : Query) f => finishSeparable f) compile_poly
    (const (encOut := O) none) (finishSeparable_poly.comp (snd Q C))
  have stage : ComputableInPolyTime attempt Q O :=
    first.of_enc_eq (fun q => by cases h : compile q <;> simp [attempt,h])
  have solver := optionElimWithInput (body := fun (_ : Query) b => some b) stage GuardKnockout.run_poly
    ((optionSome B).comp (snd Q B))
  exact solver.of_enc_eq (fun q => by cases h : attempt q <;> simp [run,h])

end CanonicalResidual.PinSummary.ExteriorScope.GuardFactor
