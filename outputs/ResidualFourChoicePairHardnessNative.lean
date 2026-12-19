import ResidualFourChoicePairHardnessPorts
import ResidualFourChoiceClauseInputNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.PairHardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev I := encPair R encUnary

private theorem liftLiteral_poly : ComputableInPolyTime liftLiteral L L := by
  exact (binary_add' (binary_mul' (const 2) (fst encNat encBool)) (const 6)).prod (snd encNat encBool)

private theorem head_poly : ComputableInPolyTime (fun r : Clause Nat => r.take 1) R R := by
  let one := cons' (listHeadDWithInput (id' (encIn := R)) (const (encOut := L) (0,false)))
    (const (encOut := R) [])
  exact ((decide_eq' (length_list L) (const 0)).ite (const []) one).of_enc_eq
    (fun r => by cases r <;> rfl)

private theorem tail_poly : ComputableInPolyTime (fun r : Clause Nat => r.drop 1) R R :=
  (listTail L).of_enc_eq (fun r => by cases r <;> rfl)

private theorem guardRows_poly : ComputableInPolyTime guardRows I encCNF := by
  let index := unary_to_binary.comp (snd R encUnary)
  let aux := binary_add' (binary_mul' (const 2) index) (const 5)
  let head := ((ComputableInPolyTime.map liftLiteral_poly).comp head_poly).comp (fst R encUnary)
  let tail := ((ComputableInPolyTime.map liftLiteral_poly).comp tail_poly).comp (fst R encUnary)
  let first := cons' (const (encOut := L) (0,false)) (cons' (aux.prod (const (encOut := encBool) true)) head)
  let second := cons' (aux.prod (const (encOut := encBool) false)) tail
  exact cons' first (cons' second (const (encOut := encCNF) []))

theorem raw_poly : ComputableInPolyTime raw encCNF encCNF := by
  have guards := flatMapWithInput (f := fun (_ : CNF Nat) p => guardRows p) (zipIdx R)
    (guardRows_poly.comp (snd encCNF I))
  exact listAppend' (const (encOut := encCNF) selectors) guards

theorem query_poly : ComputableInPolyTime query encCNF encTable :=
  compile_poly.comp (raw_poly.comp (widthCheck_poly.ite id' (const (encOut := encCNF) [[]])))

theorem pair_decision_hard : NPHard encTable PairDecision :=
  ThreeSAT_npHard.trans ⟨query,query_poly,query_exact⟩

theorem P_eq_NP_of_exact_pair_refutations
    {reject : Table → Bool} (poly : ComputableInPolyTime reject encTable encBool)
    (exactRefutation : ∀ f, reject (query f) = true ↔ query f ∉ PairDecision)
    {A : Type} (encA : A ↪ List Bool) : P encA = NP encA := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ encA
  refine ⟨fun f => !(reject (query f)),bool_not.comp (poly.comp query_poly),?_⟩
  intro f
  rw [query_exact,Bool.not_eq_true']
  constructor
  · intro model
    exact Bool.eq_false_of_not_eq_true (fun yes => ((exactRefutation f).mp yes) model)
  · intro no
    by_contra miss
    exact Bool.false_ne_true (no.symm.trans ((exactRefutation f).mpr miss))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.PairHardness
