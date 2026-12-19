import AffineConditionalSyndromeMatchingAbsorbProjection
import AffineConditionalSyndromeMixedMatchingNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev B := encBool
private abbrev S := encOptions
private abbrev BS := encBlocks
private abbrev I := encInstance
private abbrev O := encOption B
private abbrev N := encList U
private abbrev P := encPair U BS
private abbrev Q := encPair P N

private theorem side_poly : ComputableInPolyTime side P U :=
  unary_add' (fst U BS) ((length_list S).comp (snd U BS))

private theorem cell_poly :
    ComputableInPolyTime (fun x : (Board × List Nat) × (Nat × Nat) =>
      cell x.1.1 x.1.2 x.2.1 x.2.2) (encPair Q (encPair U U)) B := by
  let X := encPair Q (encPair U U)
  let raw := fst Q (encPair U U)
  let pos := snd Q (encPair U U)
  let i := pos.fst'
  let j := pos.snd'
  let rows := raw.fst'.snd'
  let realI := unary_lt' i raw.fst'.fst'
  let realJ := unary_lt' j ((length_list S).comp rows)
  let kept := bool_not.comp (contains raw.snd' i)
  let items := listGetDWithInput rows j ([] : Options)
  let yes := anyWithInput (test := fun (x : (Board × List Nat) × (Nat × Nat)) w => w.getD x.2.1 false)
    items (bitsGetDWithInput (snd X W) (i.comp (fst X W)) false)
  have branch := bool_and' (bool_and' (bool_and' realI realJ) kept) yes
  exact branch

attribute [local irreducible] cell in
private theorem matrix_poly :
    ComputableInPolyTime (fun q : Board × List Nat => matrix q.1 q.2) Q W := by
  let X := encPair Q U
  let input := fst Q U
  let m := snd Q U
  let outer := fst X U
  let k := snd X U
  let n := outer.snd'
  let indices := unary_range' (unary_mul' m m)
  let query := outer.fst'.prod ((unary_div' k n).prod (unary_mod' k n))
  let run := mapToBitsWithInput (f := fun (q : (Board × List Nat) × Nat) k =>
    cell q.1.1 q.1.2 (k/q.2) (k%q.2)) indices (cell_poly.comp query)
  exact run.comp (id'.prod (side_poly.comp (fst P N)))

attribute [local irreducible] BipartitePerfectMatching.maximumMatching matrix side in
private theorem maximum_poly :
    ComputableInPolyTime (fun q : Board × List Nat => maximum q.1 q.2)
      Q BipartitePerfectMatching.encUnaryEdges := by
  have input : ComputableInPolyTime (fun q : Board × List Nat => (matrix q.1 q.2,side q.1))
      Q (encPair W U) := matrix_poly.prod (side_poly.comp (fst P N))
  unfold maximum
  exact BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp input

attribute [local irreducible] maximum in
theorem rank_poly : ComputableInPolyTime (fun q : Board × List Nat => rank q.1 q.2) Q U :=
  ((length_list U).comp ((CanonicalResidual.AutarkyProfile.dedup_poly U).comp
    ((map (fst U U)).comp maximum_poly)))

attribute [local irreducible] rank in
theorem absorbed_poly : ComputableInPolyTime absorbed P N := by
  let Q' := encPair P U
  let base := fst Q' U
  let singleton := cons' (snd Q' U) (const ([] : List Nat))
  let less := unary_lt' (rank_poly.comp (base.fst'.prod singleton)) base.snd'
  let run := filterWithInput (test := fun (q : Board × Nat) j => decide (rank q.1 [j] < q.2))
    (range.comp (fst P U).fst') less
  let full := rank_poly.comp (id'.prod (const ([] : List Nat)))
  exact run.comp (id'.prod full)

private abbrev C := encPair U N

theorem paint_poly :
    ComputableInPolyTime (fun p : (Nat × List Nat) × Bits => paint p.1.1 p.1.2 p.2)
      (encPair C W) W := by
  let Q' := encPair C W
  let content := fst Q' U
  let atPos := snd Q' U
  let n := (fst C W).fst'
  let original := bitsGetDWithInput content.snd' atPos false
  let keep := bool_not.comp (contains content.fst'.snd' atPos)
  exact mapToBitsWithInput (f := fun (p : (Nat × List Nat) × Bits) j =>
    p.2.getD j false && !p.1.2.contains j) (range.comp n) (bool_and' original keep)

attribute [local irreducible] paint in
theorem paintBlocks_poly :
    ComputableInPolyTime (fun p : (Nat × List Nat) × Blocks => paintBlocks p.1.1 p.1.2 p.2)
      (encPair C BS) BS := by
  let R' := encPair C S
  let A := encPair R' W
  let env := fst R' W
  let project := paint_poly.comp (env.fst'.prod (snd R' W))
  let raw := mapWithInput (f := fun (p : (Nat × List Nat) × Options) w => paint p.1.1 p.1.2 w)
    (snd C S) project
  let remove := eraseDupsByWithInput (r := fun (_ : (Nat × List Nat) × Options) a b => decide (a=b))
    raw (decide_eq' (fst A W).snd' (snd A W))
  exact mapWithInput (f := fun (p : (Nat × List Nat) × Blocks) row =>
    (row.map (paint p.1.1 p.1.2)).eraseDupsBy (fun x y => decide (x=y)))
    (snd C BS) (remove.comp ((fst (encPair C BS) S).fst'.prod (snd (encPair C BS) S)))

attribute [local irreducible] absorbed paint paintBlocks MixedMatching.ordinary MixedMatching.exceptional in
theorem prepare_poly : ComputableInPolyTime prepare I I := by
  let target := fst W BS
  let width := length_bits.comp target
  let normal := MixedMatching.ordinary_poly
  let exc := MixedMatching.exceptional_poly
  let removed := absorbed_poly.comp (width.prod normal)
  let settings := width.prod removed
  let nt := paint_poly.comp (settings.prod target)
  let next := listAppend' (paintBlocks_poly.comp (settings.prod exc)) normal
  exact nt.prod next

def attempt (q : Instance) : Option Bool :=
  let r := BasisComponents.normalize q
  let bs := BasisComponents.basis r
  if inSpan bs r.1 then MixedMatching.adaptive (prepare (BasisComponents.transform r bs))
  else some false

theorem attempt_sound {q : Instance} {v : Bool} (out : attempt q = some v) :
    v = true ↔ RePair.HasSum q := by
  let r := BasisComponents.normalize q
  let bs := BasisComponents.basis r
  let coordinates := BasisComponents.transform r bs
  have wide := BasisComponents.normalize_width q
  change (if inSpan bs r.1 then MixedMatching.adaptive (prepare coordinates) else some false) = some v at out
  cases tested : inSpan bs r.1 with
  | true =>
    have yes : MixedMatching.adaptive (prepare coordinates) = some v :=
      by simpa only [tested,ite_true] using out
    unfold MixedMatching.adaptive at yes
    exact ((MixedMatching.attempt_sound yes).trans (prepare_exact coordinates)).trans
      ((BasisComponents.transform_exact r wide tested).trans (BasisComponents.normalize_exact q).symm)
  | false =>
    have eq : false = v := Option.some.inj (by simpa only [tested,Bool.false_eq_true,ite_false] using out)
    have no := BasisComponents.outside_basis wide tested
    simp [← eq,BasisComponents.normalize_exact q,no]

attribute [local irreducible] MixedMatching.adaptive prepare BasisComponents.normalize BasisComponents.basis
  BasisComponents.transform in
theorem attempt_poly : ComputableInPolyTime attempt I O := by
  let norm := BasisComponents.normalize_poly
  let bs := BasisComponents.basis_poly.comp norm
  let supports := inSpan_poly.comp (bs.prod norm.fst')
  let coords := BasisComponents.transform_poly.comp (norm.prod bs)
  exact supports.ite (MixedMatching.adaptive_poly.comp (prepare_poly.comp coords)) (const (some false))

def solve (q : Instance) : Option Bool :=
  (attempt q).orElse (fun _ => MixedMatching.solve q)

attribute [local irreducible] attempt MixedMatching.solve in
theorem solve_sound {q : Instance} {v : Bool} (hit : solve q = some v) :
    v = true ↔ RePair.HasSum q := by
  cases mode : attempt q with
  | none => exact MixedMatching.solve_sound (by simpa [solve,mode] using hit)
  | some b =>
    have eq : b = v := by simpa [solve,mode] using hit
    exact eq ▸ attempt_sound mode

attribute [local irreducible] attempt MixedMatching.solve in
theorem solve_retains {q : Instance} {v : Bool} (prior : MixedMatching.solve q = some v) :
    solve q = some v := by
  cases mode : attempt q with
  | none => simp [solve,mode,prior]
  | some b =>
    have eq : b = v := Bool.eq_iff_iff.mpr
      ((attempt_sound mode).trans (MixedMatching.solve_sound prior).symm)
    simp [solve,mode,eq]

attribute [local irreducible] attempt MixedMatching.solve in
theorem solve_poly : ComputableInPolyTime solve I O := by
  let dispatch := optionElimWithInput (body := fun (_ : Instance) b => some b)
    attempt_poly MixedMatching.solve_poly ((optionSome B).comp (snd I B))
  exact dispatch.of_enc_eq (fun q => by unfold solve; cases attempt q <;> rfl)

end BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.AbsorbedSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime MatchingAbsorb.solve

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev O := encOption B

def attempt (ms : Menus) : Option Bool := MatchingAbsorb.solve (Closure.closed ms)

theorem attempt_poly : ComputableInPolyTime attempt MS O :=
  MatchingAbsorb.solve_poly.comp Closure.closed_poly

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  change MatchingAbsorb.solve (Closure.closed (menusFor f)) = some v at out
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact ((MatchingAbsorb.solve_sound out).trans (Closure.closed_exact nd)).trans
    (((exists_congr fun bits => (learn_none nd bits).symm)).trans (learnThreeSAT_exact f))

theorem attemptCNF_retains {f : CNF Nat} {v : Bool} (out : MixedSplit.attemptCNF f = some v) :
    attemptCNF f = some v := by
  change MixedMatching.solve (Closure.closed (menusFor f)) = some v at out
  change MatchingAbsorb.solve (Closure.closed (menusFor f)) = some v
  exact MatchingAbsorb.solve_retains out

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

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure.AbsorbedSplit
