import AffineConditionalSyndromeClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

namespace BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure

open Cslib SpanQuotient Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev A := DensePair.encBlockPair
private abbrev L := DensePair.encPairs
private abbrev G := encProgram
private abbrev C := encPair U G
private abbrev M := encMixed
private abbrev Context := Nat × Program

private def Width (m : Nat) (rows : Options) : Prop :=
  ∀ v ∈ rows, v.length = m

private def Uniform (q : Mixed) : Prop :=
  (∀ p ∈ q.2.1, Width q.1.length p.1 ∧ Width q.1.length p.2) ∧
    ∀ block ∈ q.2.2, Width q.1.length block

private theorem projectBlock_width (m : Nat) (code : Program) (b : Options) :
    Width m (projectBlock m code b) := by
  intro v used
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp used)
  exact apply_length m code x

private theorem projectPairs_width (m : Nat) (code : Program) (ps : List DensePair.Pair) :
    ∀ p ∈ projectPairs m code ps, Width m p.1 ∧ Width m p.2 := by
  intro p hp
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨projectBlock_width m code w.1, projectBlock_width m code w.2⟩

private theorem projectBlocks_width (m : Nat) (code : Program) (bs : Blocks) :
    ∀ b ∈ projectBlocks m code bs, Width m b := by
  intro b hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
  exact projectBlock_width m code x

private theorem regularize_uniform (q : Mixed) : Uniform (regularize q) :=
  ⟨projectPairs_width q.1.length [] q.2.1, projectBlocks_width q.1.length [] q.2.2⟩

private theorem round_uniform (q : Mixed) : Uniform (projectRound q) := by
  have width : (projectRound q).1.length = q.1.length := apply_length ..
  unfold Uniform
  rw [width]
  exact ⟨projectPairs_width q.1.length (loadProjection q) (rejected q),
    projectBlocks_width q.1.length (loadProjection q) q.2.2⟩

private theorem projectBlock_size {m : Nat} (code : Program) {b : Options} (width : Width m b) :
    (S (projectBlock m code b)).length ≤ (S b).length := by
  have raw : (S (b.map (applyProgram m code))).length ≤ (S b).length := by
    apply length_encList_map_le W W
    intro x hx
    simp only [encBits_apply, apply_length, width _ hx, le_refl]
  exact (length_encList_sublist W (List.eraseDupsBy_sublist _)).trans raw

private theorem projectPair_size {m : Nat} (code : Program) (p : DensePair.Pair)
    (valid : Width m p.1 ∧ Width m p.2) :
    (A (projectPair m code p)).length ≤ (A p).length := by
  have left := projectBlock_size code valid.1
  have right := projectBlock_size code valid.2
  change (encPair S S (projectBlock m code p.1, projectBlock m code p.2)).length ≤
    (encPair S S p).length
  simp only [length_encPair]
  omega

private theorem projectRound_size (q : Mixed) (valid : Uniform q) :
    (M (projectRound q)).length ≤ (M q).length := by
  let m := q.1.length
  let code := loadProjection q
  have subset : (rejected q).Sublist q.2.1 := List.filter_sublist
  have pairSize : (L (projectPairs m code (rejected q))).length ≤ (L q.2.1).length :=
    (length_encList_map_le A A (fun p hp => projectPair_size code p (valid.1 p (subset.subset hp)))).trans
      (length_encList_sublist A subset)
  have restSize : (B (projectBlocks m code q.2.2)).length ≤ (B q.2.2).length :=
    length_encList_map_le S S (fun b hb => projectBlock_size code (valid.2 b hb))
  have targetSize : (W (projectRound q).1).length = (W q.1).length := apply_length ..
  change (encPair W (encPair L B) (projectRound q)).length ≤ (encPair W (encPair L B) q).length
  simp only [length_encPair, targetSize]
  change 2 * (W q.1).length + 1 +
      (2 * (L (projectPairs m code (rejected q))).length + 1 +
        (B (projectBlocks m code q.2.2)).length) ≤
    2 * (W q.1).length + 1 + (2 * (L q.2.1).length + 1 + (B q.2.2).length)
  omega

private theorem iterate_size (q : Mixed) (n : Nat) :
    Uniform ((step^[n]) (regularize q)) ∧
      (M ((step^[n]) (regularize q))).length ≤ (M (regularize q)).length := by
  induction n with
  | zero => exact ⟨regularize_uniform q, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold step
    split
    · exact ih
    · exact ⟨round_uniform _, (projectRound_size _ ih.1).trans ih.2⟩

theorem close_size (q : Mixed) :
    (encMixed (close q)).length ≤ (encMixed (regularize q)).length :=
  (iterate_size q q.2.1.length).2

private theorem projectPair_poly :
    ComputableInPolyTime (fun q : Context × DensePair.Pair => projectPair q.1.1 q.1.2 q.2)
      (encPair C A) A := by
  let ctx := fst C A
  let p := snd C A
  exact (projectBlock_poly.comp (ctx.prod p.fst')).prod (projectBlock_poly.comp (ctx.prod p.snd'))

attribute [local irreducible] projectPair

private theorem projectPairs_poly :
    ComputableInPolyTime (fun q : Context × List DensePair.Pair => projectPairs q.1.1 q.1.2 q.2)
      (encPair C L) L := by
  let ctx := (fst (encPair C L) A).fst'
  exact mapWithInput (f := fun (q : Context × List DensePair.Pair) p =>
    projectPair q.1.1 q.1.2 p) (snd C L) (projectPair_poly.comp (ctx.prod (snd (encPair C L) A)))

private theorem regularize_poly : ComputableInPolyTime regularize M M := by
  let target := fst W (encPair L B)
  let data := snd W (encPair L B)
  let ctx := (length_bits.comp target).prod (const (encOut := G) [])
  exact target.prod ((projectPairs_poly.comp (ctx.prod data.fst')).prod
    (projectBlocks_poly.comp (ctx.prod data.snd')))

attribute [local irreducible] DensePair.dense DensePair.summarize projectPairs regularize

set_option maxHeartbeats 750000 in
private theorem pairCheck_poly : ComputableInPolyTime
    (fun q : Mixed × DensePair.Pair => DensePair.dense q.1.1.length q.2)
      (encPair M A) encBool :=
  DensePair.dense_poly.comp (((length_bits.comp (fst M A).fst').prod (snd M A)))

private theorem selected_poly : ComputableInPolyTime
    (fun q : Mixed => selected q.1.length q.2.1) M L := by
  exact filterWithInput (test := fun (q : Mixed) p => DensePair.dense q.1.length p)
    (snd W (encPair L B)).fst' pairCheck_poly

private theorem quiet_poly : ComputableInPolyTime quiet M encBool :=
  (listIsEmpty' A).comp selected_poly

private theorem rejected_poly : ComputableInPolyTime rejected M L := by
  exact filterWithInput (test := fun (q : Mixed) p => !DensePair.dense q.1.length p)
    (snd W (encPair L B)).fst' (bool_not.comp pairCheck_poly)

attribute [local irreducible] selected quiet rejected SpanQuotient.prepare

private abbrev ColumnInput := Nat × List DensePair.Pair
private abbrev E := encPair U L

private theorem columns_poly :
    ComputableInPolyTime (fun q : ColumnInput => DensePair.columns q.1 q.2) E S := by
  let args := fst E A
  let p := snd E A
  let one := DensePair.summarize_poly.comp (args.fst'.prod p)
  exact flatMapWithInput (f := fun (q : ColumnInput) v => (DensePair.summarize q.1 v).2)
    (snd U L) one.snd'

attribute [local irreducible] DensePair.columns SpanQuotient.build

set_option maxHeartbeats 500000 in
private theorem loadProjection_poly : ComputableInPolyTime loadProjection M G := by
  unfold loadProjection
  let w := length_bits.comp (fst W (encPair L B))
  let cols := columns_poly.comp (w.prod selected_poly)
  exact build_poly.comp (w.prod cols)

attribute [local irreducible] loadProjection

set_option maxHeartbeats 850000 in
private theorem projectRound_poly : ComputableInPolyTime projectRound M M := by
  let m := length_bits.comp (fst W (encPair L B))
  let context := m.prod loadProjection_poly
  let pairs := projectPairs_poly.comp (context.prod rejected_poly)
  let rest := projectBlocks_poly.comp (context.prod (snd W (encPair L B)).snd')
  exact prepare_poly.fst'.prod (pairs.prod rest)

attribute [local irreducible] projectRound

private theorem step_poly : ComputableInPolyTime step M M :=
  quiet_poly.ite id' projectRound_poly

theorem close_poly : ComputableInPolyTime close M M := by
  unfold close
  exact iterate ((length_list A).comp (snd W (encPair L B)).fst') regularize_poly step_poly
    regularize_poly.polyBounded_length (fun q n _ => (iterate_size q n).2)

private theorem unpack_poly : ComputableInPolyTime DensePair.unpack L B := by
  let pair := snd L A
  exact flatMapWithInput (f := fun (_ : List DensePair.Pair) v => [v.1, v.2])
    id' (cons' pair.fst' (cons' pair.snd' (const [])))

theorem asInstance_poly : ComputableInPolyTime asInstance M encInstance := by
  let data := snd W (encPair L B)
  exact (fst W (encPair L B)).prod (listAppend' (unpack_poly.comp data.fst') data.snd')

attribute [local irreducible] close asInstance

theorem solve_poly : ComputableInPolyTime (fun q : Nat × Mixed => solve q.1 q.2)
    (encPair U M) (encOption encBool) := by
  let ready := (asInstance_poly.comp close_poly).comp (snd U M)
  exact run_poly.comp (((fst U M).prod ready.fst').prod ready.snd')

theorem automatic_poly : ComputableInPolyTime automatic M (encOption encBool) :=
  adaptive_poly.comp (asInstance_poly.comp close_poly)

end BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure
