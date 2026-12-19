import AffineConditionalSyndromeDemandPairMatching
import AffineConditionalSyndromeEnvelopeReductionNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs

open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev B := encBool
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev O := encOption B
private abbrev J := encPair U U
private abbrev G := encPair B B
private abbrev Q := encPair I (encPair J G)
private abbrev C := encPair BS W
private abbrev N := encList U
private abbrev T := encPair B U

private theorem readPair_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Bits => readPair p.1.1 p.1.2 p.2)
      (encPair J W) W := by
  let indices := fst J W
  let w := snd J W
  let a := bitsGetDWithInput w indices.fst' false
  let b := bitsGetDWithInput w indices.snd' false
  exact listToBits.comp (cons' a (cons' b (const ([] : Bits))))

attribute [local irreducible] readPair in
private theorem project_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Blocks => project p.1.1 p.1.2 p.2)
      (encPair J BS) BS := by
  let X := encPair J S
  let env := fst X W
  let code := readPair_poly.comp (env.fst'.prod (snd X W))
  let row := mapWithInput (f := fun (p : (Nat × Nat) × Options) w => readPair p.1.1 p.1.2 w)
    (snd J S) code
  let input := fst (encPair J BS) S
  exact mapWithInput (f := fun (p : (Nat × Nat) × Blocks) row => row.map (readPair p.1.1 p.1.2))
    (snd J BS) (row.comp (input.fst'.prod (snd (encPair J BS) S)))

private theorem wanted_poly : ComputableInPolyTime wanted Q W := by
  let t := (fst I (encPair J G)).fst'
  let indices := (snd I (encPair J G)).fst'
  let goal := (snd I (encPair J G)).snd'
  let a := bool_xor.comp (goal.fst'.prod (bitsGetDWithInput t indices.fst' false))
  let b := bool_xor.comp (goal.snd'.prod (bitsGetDWithInput t indices.snd' false))
  exact listToBits.comp (cons' a (cons' b (const ([] : Bits))))

attribute [local irreducible] project wanted run MixedMatching.exceptional in
theorem possible_poly : ComputableInPolyTime possible Q B := by
  let q := fst I (encPair J G)
  let indices := (snd I (encPair J G)).fst'
  let projected := project_poly.comp (indices.prod (MixedMatching.exceptional_poly.comp q))
  let reply := run_poly.comp (((const (encOut := U) 4).prod wanted_poly).prod projected)
  exact optionGetDWithInput reply (const false)

private theorem context_poly : ComputableInPolyTime context I C :=
  MixedMatching.ordinary_poly.prod DemandEnvelope.upper_poly

private theorem carriers_poly :
    ComputableInPolyTime (fun p : Context × Nat => carriers p.1 p.2) (encPair C U) N := by
  let X := encPair C U
  let env := fst X U
  let row := listGetDWithInput env.fst'.fst' (snd X U) ([] : Options)
  let read := bitsGetDWithInput (snd (encPair X U) W) (env.snd'.comp (fst (encPair X U) W)) false
  let valid := anyWithInput (test := fun (p : (Context × Nat) × Nat) w => w.getD p.1.2 false) row read
  exact filterWithInput (test := fun (p : Context × Nat) r => (p.1.1.getD r []).any (fun w => w.getD p.2 false))
    (range.comp ((length_list S).comp (fst C U).fst')) valid

attribute [local irreducible] carriers in
private theorem classOf_poly :
    ComputableInPolyTime (fun p : Context × Nat => classOf p.1 p.2) (encPair C U) T := by
  let length := (length_list U).comp carriers_poly
  let only := decide_eq' length (const 1)
  let owner := (headD (encA := U) 0).comp carriers_poly
  have found := (const (encOut := B) false).prod owner
  have separate := (const (encOut := B) true).prod (snd C U)
  exact (only.ite found separate).of_enc_eq (fun _ => by simp only [classOf,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] classOf in
private theorem representative_poly :
    ComputableInPolyTime (fun p : Context × Nat => representative p.1 p.2) (encPair C U) U := by
  let X := encPair C U
  let env := fst X U
  let j := snd X U
  let hot := bitsGetDWithInput env.fst'.snd' j false
  let labels := beq (classOf_poly.comp (env.fst'.prod j)) (classOf_poly.comp env)
  let find := findWithInput (test := fun (p : Context × Nat) j =>
    p.1.2.getD j false && classOf p.1 j == classOf p.1 p.2)
    (range.comp (length_bits.comp (fst C U).snd')) (bool_and' hot labels)
  exact optionGetDWithInput find (snd C U)

attribute [local irreducible] representative in
private theorem representatives_poly : ComputableInPolyTime representatives C N := by
  let indices := range.comp (length_bits.comp (snd BS W))
  let hot := bitsGetDWithInput (fst C U).snd' (snd C U) false
  let selected := filterWithInput (test := fun (p : Context) i => p.2.getD i false) indices hot
  exact mapWithInput (f := fun ctx i => representative ctx i) selected representative_poly

attribute [local irreducible] representatives in
theorem representativeMask_poly : ComputableInPolyTime representativeMask C W := by
  let Y := encPair W N
  let probes := range.comp (length_bits.comp (fst W N))
  let valid := contains (fst Y U).snd' (snd Y U)
  let program := mapToBitsWithInput (f := fun (p : Bits × List Nat) i => p.2.contains i) probes valid
  exact program.comp ((snd BS W).prod representatives_poly)

abbrev TestInput := (Instance × Context) × (Nat × Nat)

attribute [local irreducible] classOf possible in
private theorem pairPass_poly : ComputableInPolyTime
    (fun p : TestInput => pairPass p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair I C) J) B := by
  let env := fst (encPair I C) J
  let pos := snd (encPair I C) J
  let ctx := env.snd'
  let apart := bool_not.comp (beq pos.fst' pos.snd')
  let same := beq (classOf_poly.comp (ctx.prod pos.fst')) (classOf_poly.comp (ctx.prod pos.snd'))
  let inspect := possible_poly.comp (env.fst'.prod (pos.prod (const (encOut := G) (true,true))))
  exact (bool_and' apart same).ite (bool_not.comp inspect) (const true)

attribute [local irreducible] pairPass context in
theorem consistent_poly : ComputableInPolyTime consistent I B := by
  let R := encPair I C
  let X := encPair R U
  let outer := fst X U
  let i := outer.snd'
  let j := snd X U
  let query := outer.fst'.prod (i.prod j)
  let indices := range.comp (length_bits.comp (snd I C).snd')
  let one := allWithInput (test := fun (p : (Instance × Context) × Nat) j =>
    pairPass p.1.1 p.1.2 p.2 j) (indices.comp (fst R U)) (pairPass_poly.comp query)
  let all := allWithInput (test := fun (p : Instance × Context) i =>
    (List.range p.2.2.length).all (pairPass p.1 p.2 i)) indices one
  exact all.comp (id'.prod context_poly)

attribute [local irreducible] representativeMask context consistent DemandEnvelope.nonemptyRows
  DemandEnvelope.checkDemand MixedMatching.exceptional in
theorem accepts_poly : ComputableInPolyTime accepts I B := by
  let nonempty := DemandEnvelope.nonemptyRows_poly.comp MixedMatching.exceptional_poly
  let target := representativeMask_poly.comp context_poly
  let matchYes := DemandEnvelope.checkDemand_poly.comp (id'.prod target)
  exact bool_and' (bool_and' nonempty matchYes) consistent_poly

def attemptInBasis (q : Instance) : Option Bool :=
  let r := BasisComponents.normalize q
  let bs := BasisComponents.basis r
  if inSpan bs r.1 then
    if accepts (BasisComponents.transform r bs) then some true else none
  else some false

theorem attemptInBasis_sound {q : Instance} {v : Bool} (out : attemptInBasis q = some v) :
    v = true ↔ RePair.HasSum q := by
  let r := BasisComponents.normalize q
  let bs := BasisComponents.basis r
  let coords := BasisComponents.transform r bs
  have wide := BasisComponents.normalize_width q
  change (if inSpan bs r.1 then (if accepts coords then some true else none) else some false) = some v at out
  cases span : inSpan bs r.1 with
  | false =>
    have eq : false = v := Option.some.inj (by simpa only [span,Bool.false_eq_true,ite_false] using out)
    have no := BasisComponents.outside_basis wide span
    simp [← eq,BasisComponents.normalize_exact q,no]
  | true =>
    cases pass : accepts coords with
    | false => simp [span,pass] at out
    | true =>
      have eq : true = v := Option.some.inj (by simpa only [span,pass,ite_true] using out)
      have yes := (BasisComponents.normalize_exact q).mpr
        ((BasisComponents.transform_exact r wide span).mp (accepts_sound pass))
      simp [← eq,yes]

attribute [local irreducible] accepts BasisComponents.normalize BasisComponents.basis BasisComponents.transform in
theorem attemptInBasis_poly : ComputableInPolyTime attemptInBasis I O := by
  let norm := BasisComponents.normalize_poly
  let bs := BasisComponents.basis_poly.comp norm
  let supports := inSpan_poly.comp (bs.prod norm.fst')
  let coords := BasisComponents.transform_poly.comp (norm.prod bs)
  let safe := (accepts_poly.comp coords).ite (const (encOut := O) (some true)) (const none)
  exact supports.ite safe (const (some false))

def solve (q : Instance) : Option Bool :=
  (attemptInBasis q).orElse (fun _ => DemandEnvelope.solve q)

attribute [local irreducible] attemptInBasis DemandEnvelope.solve in
theorem solve_sound {q : Instance} {v : Bool} (hit : solve q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases mode : attemptInBasis q with
  | none => exact DemandEnvelope.solve_sound (by simpa [solve,mode] using hit)
  | some b =>
    have eq : b = v := by simpa [solve,mode] using hit
    exact eq ▸ attemptInBasis_sound mode

attribute [local irreducible] attemptInBasis DemandEnvelope.solve in
theorem solve_retains {q : Instance} {v : Bool} (prior : DemandEnvelope.solve q = some v) :
    solve q = some v := by
  cases mode : attemptInBasis q with
  | none => simp [solve,mode,prior]
  | some b =>
    have eq : b = v := Bool.eq_iff_iff.mpr
      ((attemptInBasis_sound mode).trans (DemandEnvelope.solve_sound prior).symm)
    simp [solve,mode,eq]

attribute [local irreducible] attemptInBasis DemandEnvelope.solve in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let dispatch := optionElimWithInput (body := fun (_ : Instance) b => some b)
    attemptInBasis_poly DemandEnvelope.solve_poly ((optionSome B).comp (snd I B))
  exact dispatch.of_enc_eq (fun q => by unfold solve; cases attemptInBasis q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandPairs

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.PairDemandSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime DemandPairs.solve

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := DemandPairs.solve (Closure.closed ms)

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  DemandPairs.solve_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  change DemandPairs.solve (Closure.closed (menusFor f)) = some v at out
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact ((DemandPairs.solve_sound out).trans (Closure.closed_exact nd)).trans
    (((exists_congr fun bits => (learn_none nd bits).symm)).trans (learnThreeSAT_exact f))

theorem attemptCNF_retains {f : CNF Nat} {v : Bool} (out : EnvelopeSplit.attemptCNF f = some v) :
    attemptCNF f = some v := by
  change DemandEnvelope.solve (Closure.closed (menusFor f)) = some v at out
  change DemandPairs.solve (Closure.closed (menusFor f)) = some v
  exact DemandPairs.solve_retains out

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF encCNF O := by
  unfold attemptCNF
  exact attempt_poly.comp menusFor_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, attemptCNF f = some b)
    {Input : Type} (encoding : Input ↪ List Bool) : P encoding = NP encoding := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (attemptCNF f).getD false)
    (optionGetDWithInput attemptCNF_poly (const false)) _ encoding
  intro f
  obtain ⟨v,hv⟩ := total f
  simpa only [hv,Option.getD_some] using attemptCNF_sound hv

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.PairDemandSplit
