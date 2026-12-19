import ResidualBinaryBankLogSelector

namespace CanonicalResidual.BinaryBankHull.LogSelector

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 5500
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime encPair encList

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev F := Barrier.encBanks
private abbrev K := encPair F U
private abbrev W := encPair encBits U
private abbrev D := encPair U U
private abbrev I := encPair B U
private abbrev X := encPair K W
private abbrev V := encList N

abbrev encQuery := encPair encCNF (encList encNat)

theorem public_name_poly : ComputableInPolyTime publicName N N :=
  binary_mul' id' (const 3)

private theorem selector_poly : ComputableInPolyTime selector U N :=
  binary_add' (binary_mul' unary_to_binary (const 3)) (const 1)

private theorem flag_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => flag p.1.1 p.1.2 p.2) (encPair D U) N := by
  let pair := fst D U
  let a := unary_to_binary.comp pair.fst'
  let b := unary_to_binary.comp pair.snd'
  let c := unary_to_binary.comp (snd D U)
  have slot := binary_add' (binary_mul' b (binary_add' a (const 1))) c
  exact binary_add' (binary_mul' slot (const 3)) (const 2)

private theorem trigger_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × (Bool × Nat) => trigger p.1.1 p.1.2 p.2)
      (encPair D I) R := by
  let input := fst D I
  let bit := snd D I
  let place := bit.snd'
  let start := (flag_poly.comp (input.prod place)).prod (const (encOut := B) false)
  let read := (selector_poly.comp place).prod (bool_not.comp bit.fst')
  let finish := (flag_poly.comp (input.prod (unary_add' place (const 1)))).prod (const (encOut := B) true)
  exact cons' start (cons' read (cons' finish (const (encOut := R) [])))

private theorem guard_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => guard p.1 p.2) (encPair N R) R := by
  have literal := (public_name_poly.comp (fst N B)).prod (snd N B)
  exact cons' ((fst N R).prod (const (encOut := B) false)) ((map literal).comp (snd N R))

attribute [local irreducible] flag guard trigger in
private theorem block_poly :
    ComputableInPolyTime (fun p : (Banks × Nat) × (Word × Nat) => block p.1.1 p.1.2 p.2) X C := by
  let args := fst K W
  let word := snd K W
  let i := word.snd'
  let k := args.snd'
  let header := k.prod i
  let allBits := (zipIdx B).comp (bitsToList.comp word.fst')
  have gate := trigger_poly.comp ((header.comp (fst X I)).prod (snd X I))
  have chain := mapWithInput (f := fun (p : (Banks × Nat) × (Word × Nat)) q => trigger p.1.2 p.2.2 q) allBits gate
  have formulas := listGetDWithInput args.fst' i impossibleBank
  have leaf := flag_poly.comp (header.prod k)
  have attach := guard_poly.comp ((leaf.comp (fst X R)).prod (snd X R))
  have pending := mapWithInput (f := fun (p : (Banks × Nat) × (Word × Nat)) r => guard (flag p.1.2 p.2.2 p.1.2) r)
    formulas attach
  let start := flag_poly.comp (header.prod (const 0))
  have root := cons' (start.prod (const (encOut := B) true)) (const (encOut := R) [])
  exact cons' root (listAppend' chain pending)

theorem width_poly : ComputableInPolyTime width F U :=
  unary_add' (unary_log_two.comp (unary_add' (length_list C) (const 1))) (const 1)

theorem selectors_poly : ComputableInPolyTime selectors F V :=
  (map selector_poly).comp (ComputableInPolyTime.range.comp width_poly)

private theorem code_budget :
    PolyBounded (fun fs : Banks => (F fs).length) (fun fs => 2 ^ width fs) := by
  have count : ComputableInPolyTime (fun fs : Banks => fs.length + 1) F U :=
    unary_add' (length_list C) (const 1)
  have bounded : PolyBounded (fun fs : Banks => (F fs).length) (fun fs => fs.length + 1) := by
    simpa only [encUnary_apply,List.length_replicate] using count.polyBounded_length
  exact ((PolyBounded.const 2).mul bounded).mono (fun fs => by
    simpa only [length_enumList] using code_count fs)

theorem encode_poly : ComputableInPolyTime encode F C := by
  have words := bitsEnumList_of_polyBounded width_poly code_budget
  have numbered := (zipIdx encBits).comp words
  let context := fst F W
  let w := snd F W
  have one := block_poly.comp ((context.prod (width_poly.comp context)).prod w)
  exact flatMapWithInput (f := fun (b : Banks) q => block b (width b) q) numbered one

theorem ports_poly : ComputableInPolyTime ports F V :=
  (map public_name_poly).comp names_poly

theorem reduction_poly : ComputableInPolyTime reduction C encQuery :=
  (encode_poly.prod ports_poly).comp Barrier.reduce_poly

def Language : Set Query := {q | Represented q}

theorem recognition_coNP_hard : coNPHard encQuery Language :=
  EUThreeSAT_npHard.compl.trans ⟨reduction,reduction_poly,fun f => (exactly_binary_iff_unsat f).symm⟩

abbrev encCertified := encPair encQuery (encList encNat)

def certifiedReduction (f : CNF Nat) : Query × List Nat :=
  (reduction f,selectors (Barrier.reduce f))

theorem certified_reduction_poly : ComputableInPolyTime certifiedReduction C encCertified :=
  reduction_poly.prod (selectors_poly.comp Barrier.reduce_poly)

theorem supplied_cover (f : CNF Nat) :
    SourceBackdoor.Cover (SourceBackdoor.supports (certifiedReduction f).1.1) (certifiedReduction f).2 ∧
    (certifiedReduction f).2.length ≤ SourceBackdoor.budget (certifiedReduction f).1.1 :=
  ⟨selectors_cover (Barrier.reduce_unit_shape f),selectors_budget (Barrier.reduce f)⟩

theorem certified_coNP_hard : coNPHard encCertified {q | Represented q.1} :=
  EUThreeSAT_npHard.compl.trans ⟨certifiedReduction,certified_reduction_poly,fun f => (exactly_binary_iff_unsat f).symm⟩

theorem P_eq_NP_of_log_cover_recognizer (check : Query → Bool)
    (native : ComputableInPolyTime check encQuery B)
    (correct : ∀ q, (∀ r ∈ q.1,r.length ≤ 3) →
      (∃ xs,SourceBackdoor.Cover (SourceBackdoor.supports q.1) xs ∧ xs.length ≤ SourceBackdoor.budget q.1) →
      (check q = true ↔ Represented q)) {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !check (reduction f),bool_not.comp (native.comp reduction_poly),fun f => ?_⟩
    have h := reduction_promise f
    have eq := (correct (reduction f) h.1 h.2).trans (exactly_binary_iff_unsat f)
    cases hc : check (reduction f) <;> simp_all
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.BinaryBankHull.LogSelector
