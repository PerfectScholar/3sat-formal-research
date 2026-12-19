import ResidualTwoPinChoiceRecoveryTags

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 8500
set_option maxHeartbeats 2650000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev I := encPair C N
private abbrev CC := encPair C C
private abbrev RC := encPair R R

private theorem mark_poly (offset : Nat) :
    ComputableInPolyTime (negativeMark offset) N L := by
  let n := id' (encIn := N)
  have nCode := binary_add' (binary_mul' (const 3) n) (const offset)
  have raw := binary_add' (binary_mul' (const 3) nCode) (const 0)
  exact raw.prod (const false)

private theorem findMark_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => findMark p k) I (encOption R) := by
  let wanted := (mark_poly k).comp (fst I R).snd'
  let test := contains (snd I R) wanted
  exact findWithInput (test := fun (p : CNF Nat × Nat) r => r.contains (negativeMark k p.2))
    (fst C N) test

private theorem readOrigin_poly : ComputableInPolyTime readOrigin L L :=
  (binary_div' (fst N B) (const 9)).prod (snd N B)

private theorem origin0_poly : ComputableInPolyTime origin0 L B :=
  beq (binary_mod' (fst N B) (const 9)) (const 6)

private theorem readBlock_poly : ComputableInPolyTime readBlock RC R :=
  (map readOrigin_poly).comp ((filter origin0_poly).comp (listAppend L))

private theorem readAt_poly : ComputableInPolyTime readAt I C := by
  let withMid := encPair I R
  let mid := (fst withMid R).snd'
  let last := snd withMid R
  let one := cons' (readBlock_poly.comp (mid.prod last)) (const [])
  let checkLast := (findMark_poly 4).comp (fst I R)
  let branch := optionElimWithInput
    (body := fun (p : (CNF Nat × Nat) × Clause Nat) last => [readBlock (p.2,last)])
    checkLast (const []) one
  let read := optionElimWithInput (body := fun (p : CNF Nat × Nat) mid =>
      (findMark p 4).elim [] (fun last => [readBlock (mid,last)]))
    (findMark_poly 3) (const []) branch
  apply read.of_enc_eq
  intro p
  unfold readAt
  cases findMark p 3 <;> cases findMark p 4 <;> rfl

theorem recover_poly : ComputableInPolyTime recover C C := by
  let indices := range.comp (length_list R)
  let index := unary_to_binary.comp (snd C U)
  exact flatMapWithInput (f := fun (f : CNF Nat) i => readAt (f,i)) indices
    (readAt_poly.comp ((fst C U).prod index))

private theorem sameLiterals_poly : ComputableInPolyTime sameLiterals RC B := by
  have forward := allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l)
    (fst R R) (contains (fst RC L).snd' (snd RC L))
  have back := allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains l)
    (snd R R) (contains (fst RC L).fst' (snd RC L))
  exact bool_and' forward back

private theorem representedBy_poly : ComputableInPolyTime representedBy CC B := by
  let left := (fst (encPair CC R) R).snd'
  let right := snd (encPair CC R) R
  have find := anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) s => sameLiterals (p.2,s))
    (fst CC R).snd' (sameLiterals_poly.comp (left.prod right))
  exact allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.any (fun s => sameLiterals (r,s)))
    (fst C C) find

theorem sameClauses_poly : ComputableInPolyTime sameClauses CC B :=
  bool_and' representedBy_poly (representedBy_poly.comp ((snd C C).prod (fst C C)))

theorem validates_poly : ComputableInPolyTime validates CC B := by
  let source := snd C C
  let assembled := assemble_poly.comp source
  exact bool_and' (EUThreeSAT.computableInPolyTime_syntaxCheck.comp source)
    (sameClauses_poly.comp ((fst C C).prod assembled))

theorem unwrap_poly : ComputableInPolyTime unwrap C (encOption C) :=
  (validates_poly.ite ((optionSome C).comp (snd C C)) (const none)).comp ((id' (encIn := C)).prod recover_poly)

theorem decideRecovered_poly : ComputableInPolyTime decideRecovered C (encOption B) := by
  let run := CanonicalResidual.OppositeBinaryBalance.Feedback.decide_poly
  let q := (const (encOut := XORSAT.encoding) ([] : XORSAT.System)).prod (snd C C)
  let program := optionElimWithInput (body := fun (_ : CNF Nat) g =>
      CanonicalResidual.OppositeBinaryBalance.Feedback.decide ([],g)) unwrap_poly (const none) (run.comp q)
  exact program.of_enc_eq (fun f => by unfold decideRecovered; cases unwrap f <;> rfl)

theorem P_eq_NP_of_complete_recovered (check : CNF Nat → Bool)
    (poly : ComputableInPolyTime check C B)
    (correct : ∀ g f : CNF Nat, unwrap g = some f → (check g = true ↔ g.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨fun f => EUThreeSAT.syntaxCheck f && check (encoded f),
    bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (poly.comp encoded_poly),?_⟩
  intro f
  apply Iff.symm
  change (EUThreeSAT.syntaxCheck f && check (encoded f)) = true ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  rw [Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff]
  exact and_congr_right fun shape => (correct _ _ (unwrap_reaches f shape)).trans (encoded_sat shape)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
