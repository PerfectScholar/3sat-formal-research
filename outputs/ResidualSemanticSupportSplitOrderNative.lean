import ResidualSemanticSupportSplitOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

namespace CanonicalResidual.SemanticSupport.SplitOrder

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev K := encPair N N
private abbrev P := encPair encCNF N

set_option maxHeartbeats 1400000

theorem unpair_poly : ComputableInPolyTime Nat.unpair N K := by
  unfold Nat.unpair
  dsimp only
  let root := binary_sqrt
  let rest := binary_sub' id' (binary_mul' root root)
  apply ((binary_lt' rest root).ite (rest.prod root) (root.prod (binary_sub' rest root))).of_enc_eq
  intro n
  by_cases h : n - n.sqrt * n.sqrt < n.sqrt <;> simp [h]

private theorem aux_poly (s : Bool) :
    ComputableInPolyTime (fun r => auxiliary r s) R (encOption N) := by
  have odd : ComputableInPolyTime (fun l : Literal Nat => !SplitDecode.original l.1) L encBool :=
    bool_not.comp (beq (binary_mod' (fst N encBool) (const 2)) (const 0))
  have test : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => !SplitDecode.original p.2.1 && (p.2.2 == s))
      (encPair R L) encBool :=
    bool_and' (odd.comp (snd R L)) (beq (snd R L).snd' (const s))
  have find := findWithInput (test := fun _ l => !SplitDecode.original l.1 && (l.2 == s)) (id' (encIn := R)) test
  exact optionMapWithInput (f := fun _ (l : Literal Nat) => l.1) find (snd R L).fst'

private theorem key_poly : ComputableInPolyTime key R (encOption K) := by
  have decode : ComputableInPolyTime (fun p : Clause Nat × Nat => Nat.unpair (p.2/2))
      (encPair R N) K := unpair_poly.comp (binary_div' (snd R N) (const 2))
  have start := optionMapWithInput (f := fun _ v => ((Nat.unpair (v/2)).1,0)) (aux_poly true)
    (decode.fst'.prod (const (encOut := N) 0))
  have step := decode.fst'.prod (binary_add' decode.snd' (const 1))
  apply (optionElimWithInput (body := fun _ v => some ((Nat.unpair (v/2)).1,(Nat.unpair (v/2)).2+1))
    (aux_poly false) start ((optionSome K).comp step)).of_enc_eq
  intro r
  cases h : auxiliary r false <;> simp [key,h]

private theorem group_poly : ComputableInPolyTime group R (encOption N) :=
  optionMapWithInput (f := fun _ (p : Nat × Nat) => p.1) key_poly (snd R K).fst'

private theorem position_poly : ComputableInPolyTime position R N :=
  optionGetDWithInput (optionMapWithInput (f := fun _ (p : Nat × Nat) => p.2) key_poly (snd R K).snd') (const 0)

private theorem tagged_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => tagged p.1 p.2) P encCNF := by
  let q := encPair P R
  have hit : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => group p.2 == some p.1.2)
      (encPair P R) encBool := beq (group_poly.comp (snd P R)) ((optionSome N).comp (fst P R).snd')
  exact filterWithInput (test := fun (p : CNF Nat × Nat) r => group r == some p.2) (fst encCNF N) hit

private theorem ordered_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => ordered p.1 p.2) P encCNF := by
  let q := encPair P R
  exact insertionSortWithInput (r := fun (_ : CNF Nat × Nat) a b => position a ≤ position b)
    tagged_poly (binary_le' (position_poly.comp (fst q R).snd') (position_poly.comp (snd q R)))

private theorem slot_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => slot p.1 p.2) P encCNF :=
  ((listIsEmpty' R).comp ordered_poly).ite (const [placeholder]) ordered_poly

private theorem short_poly : ComputableInPolyTime short encCNF encCNF := by
  have unseen : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => (group p.2).isNone)
      (encPair encCNF R) encBool := by
    apply (optionElimWithInput (body := fun _ (_ : Nat) => false)
      (group_poly.comp (snd encCNF R)) (const (encOut := encBool) true)
      (const (encIn := encPair (encPair encCNF R) N) false)).of_enc_eq
    intro p
    cases h : group p.2 <;> simp [h]
  exact filterWithInput id' unseen

theorem layout_poly : ComputableInPolyTime layout encCNF encCNF := by
  have index := (map unary_to_binary).comp (range.comp (length_list R))
  have same : ComputableInPolyTime (fun f : CNF Nat => List.range f.length) encCNF (encList N) :=
    index.of_enc_eq fun _ => by simp
  exact listAppend' (flatMapWithInput (f := slot) same slot_poly) short_poly

theorem bounded_poly : ComputableInPolyTime bounded encCNF encBool := by
  let E := encPair encCNF R
  let A := encPair E N
  have length := (unary_to_binary.comp (length_list R)).comp (fst encCNF R)
  have yes : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Nat => decide (p.2 < p.1.1.length))
      A encBool := binary_lt' (snd E N) (length.comp (fst E N))
  have tag := optionElimWithInput (body := fun (p : CNF Nat × Clause Nat) i => decide (i < p.1.length))
    (group_poly.comp (snd encCNF R)) (const true) yes
  have agree : ComputableInPolyTime
      (fun p : CNF Nat × Clause Nat => ((group p.2).map fun i => decide (i < p.1.length)).getD true)
      E encBool := tag.of_enc_eq fun p => by cases h : group p.2 <;> simp [h]
  exact allWithInput id' agree

private theorem cleaned_poly : ComputableInPolyTime cleaned encCNF encCNF := by
  exact filterWithInput id' (bool_not.comp (beq (snd encCNF R) (const placeholder)))

theorem recover_poly : ComputableInPolyTime recover encCNF (encOption encCNF) :=
  bounded_poly.ite (optionMapWithInput (f := fun _ g => cleaned g)
    (SplitDecode.checkedRecover_poly.comp layout_poly) (cleaned_poly.comp (snd encCNF encCNF))) (const none)

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) := by
  have run := optionElimWithInput (body := fun _ g => ParityCatalog.attempt g) recover_poly
    (const none) (ParityCatalog.attempt_poly.comp (snd encCNF encCNF))
  exact run.of_enc_eq fun f => by cases h : recover f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.SplitOrder
