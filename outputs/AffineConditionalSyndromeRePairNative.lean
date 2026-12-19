import AffineConditionalSyndromeRePair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace BooleanWitnessAlgebra.Conditional.Syndrome.RePair

open Cslib Cslib.Logic.PL Cslib.Complexity SpanQuotient Turing.MultiTapeTM ComputableInPolyTime

private abbrev U := encUnary
private abbrev W := encBits
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev A := DensePair.encBlockPair
private abbrev EncPairs := DensePair.encPairs
private abbrev I := encInstance
private abbrev J := encPair U U
private abbrev X := encPair I J
private abbrev C := encPair U encProgram
private abbrev O := encOption encBool

private def Uniform (q : Instance) : Prop :=
  ∀ row ∈ q.2, ∀ v ∈ row, v.length = q.1.length

private theorem projected_uniform (m : Nat) (code : Program) (bs : Blocks) :
    ∀ b ∈ projectBlocks m code bs, ∀ v ∈ b, v.length = m := by
  intro b hb v hv
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp hv)
  exact apply_length m code old

private theorem regularize_uniform (q : Instance) : Uniform (regularize q) :=
  projected_uniform q.1.length [] q.2

private theorem projected_size {m : Nat} (code : Program) {bs : Blocks}
    (wide : ∀ row ∈ bs, ∀ v ∈ row, v.length = m) :
    (B (projectBlocks m code bs)).length ≤ (B bs).length := by
  apply length_encList_map_le S S
  intro row used
  have same : (S (row.map (applyProgram m code))).length ≤ (S row).length := by
    apply length_encList_map_le W W
    intro v hv
    simp only [encBits_apply, apply_length, wide row used v hv, le_refl]
  exact (length_encList_sublist W (List.eraseDupsBy_sublist _)).trans same

private theorem step_size {q : Instance} (wide : Uniform q) :
    Uniform (step q) ∧ (I (step q)).length ≤ (I q).length := by
  cases found : findPair q with
  | none => simpa [step,found] using And.intro wide (le_refl (I q).length)
  | some ij =>
    have dense := (findPair_spec found).2.2
    have tail := grouped_remainder dense
    have width : (prepare (grouped q ij)).1.length = q.1.length := apply_length ..
    have sub : (rest q ij).Sublist q.2 := by
      unfold rest
      rw [eraseAt_eq, eraseAt_eq]
      exact (List.eraseIdx_sublist _ _).trans (List.eraseIdx_sublist ..)
    have restSize := (projected_size (loadProjection (grouped q ij))
      (fun b hb => wide b (sub.subset hb))).trans (length_encList_sublist S sub)
    rw [show step q = prepare (grouped q ij) by simp [step,found]]
    constructor
    · unfold Uniform
      rw [width,tail]
      exact projected_uniform q.1.length (loadProjection (grouped q ij)) (rest q ij)
    · change (encPair W B (prepare (grouped q ij))).length ≤ (encPair W B q).length
      simp only [length_encPair, encBits_apply, width, tail]
      exact Nat.add_le_add_left restSize _

private theorem iteration_size (q : Instance) (n : Nat) :
    Uniform ((step^[n]) (regularize q)) ∧
      (I ((step^[n]) (regularize q))).length ≤ (I (regularize q)).length := by
  induction n with
  | zero => exact ⟨regularize_uniform q,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have next := step_size ih.1
    exact ⟨next.1,next.2.trans ih.2⟩

theorem close_size (q : Instance) :
    (encInstance (close q)).length ≤ (encInstance (regularize q)).length :=
  (iteration_size q _).2

theorem candidates_poly : ComputableInPolyTime candidates U (encList J) := by
  let i := (fst (encPair U U) U).snd'
  let j := snd (encPair U U) U
  let inner := mapWithInput (f := fun (q : Nat × Nat) (j : Nat) => (q.2,j))
    (range.comp (fst U U)) (i.prod j)
  exact flatMapWithInput (f := fun (n i : Nat) => (List.range n).map (fun j => (i,j))) range inner

private theorem factors_poly :
    ComputableInPolyTime (fun q : Instance × Indices => factors q.1 q.2) X A := by
  let bs := (fst I J).snd'
  let indices := snd I J
  exact (listGetDWithInput bs indices.fst' []).prod (listGetDWithInput bs indices.snd' [])

attribute [local irreducible] factors DensePair.dense

private theorem qualifies_poly :
    ComputableInPolyTime (fun q : Instance × Indices => qualifies q.1 q.2) X encBool := by
  let first := (snd I J).fst'
  let second := (snd I J).snd'
  let width := length_bits.comp (fst I J).fst'
  exact bool_and' (unary_lt' first second) (DensePair.dense_poly.comp (width.prod factors_poly))

attribute [local irreducible] candidates qualifies

theorem findPair_poly : ComputableInPolyTime findPair I (encOption J) :=
  findWithInput (test := qualifies) (candidates_poly.comp ((length_list S).comp (snd W B))) qualifies_poly

private theorem eraseAt_poly :
    ComputableInPolyTime (fun q : Blocks × Nat => eraseAt q.1 q.2) (encPair B U) B := by
  let bs := fst B U
  let i := snd B U
  exact listAppend' (listTakeWithInput bs i) (listDropWithInput bs (unary_add' i (const 1)))

attribute [local irreducible] eraseAt

private theorem grouped_poly :
    ComputableInPolyTime (fun q : Instance × Indices => grouped q.1 q.2) X encMixed := by
  let base := fst I J
  let ij := snd I J
  let erased := eraseAt_poly.comp (base.snd'.prod ij.snd')
  let rows := eraseAt_poly.comp (erased.prod ij.fst')
  exact base.fst'.prod ((cons' factors_poly (const (encOut := EncPairs) [])).prod rows)

attribute [local irreducible] prepare grouped findPair

private theorem step_poly : ComputableInPolyTime step I I := by
  let compiled := optionElimWithInput (body := fun q ij => prepare (grouped q ij))
    findPair_poly id' (prepare_poly.comp grouped_poly)
  exact compiled.of_enc_eq (fun q => by unfold step; cases findPair q <;> rfl)

private theorem regularize_poly : ComputableInPolyTime regularize I I := by
  let target := fst W B
  let ctx := (length_bits.comp target).prod (const (encOut := encProgram) [])
  exact target.prod (projectBlocks_poly.comp (ctx.prod (snd W B)))

attribute [local irreducible] step regularize

theorem close_poly : ComputableInPolyTime close I I := by
  let budget := unary_div' ((length_list S).comp (snd W B)) (const 2)
  exact iterate budget regularize_poly step_poly regularize_poly.polyBounded_length
    (fun q n _ => (iteration_size q n).2)

private theorem orElse_poly {α : Type} {K : α ↪ List Bool} {first second : α → Option Bool}
    (fast : ComputableInPolyTime first K O) (backup : ComputableInPolyTime second K O) :
    ComputableInPolyTime (fun q => (first q).orElse (fun _ => second q)) K O := by
  let keep := (optionSome encBool).comp (snd K encBool)
  exact (optionElimWithInput (body := fun (_ : α) bit => some bit) fast backup keep).of_enc_eq
    (fun q => by cases first q <;> rfl)

attribute [local irreducible] close

theorem solve_poly :
    ComputableInPolyTime (fun q : Nat × Instance => solve q.1 q.2) (encPair U I) O := by
  let cap := fst U I
  let old := snd U I
  let new := close_poly.comp old
  let rOld := run_poly.comp ((cap.prod old.fst').prod old.snd')
  let rNew := run_poly.comp ((cap.prod new.fst').prod new.snd')
  exact orElse_poly rNew rOld

theorem automatic_poly : ComputableInPolyTime automatic I O :=
  orElse_poly (adaptive_poly.comp close_poly) adaptive_poly

def staged (f : CNF Nat) : Instance :=
  PairClosure.asInstance (PairClosure.close (Occurrence.prepared f))

theorem staged_exact (f : CNF Nat) : HasSum (staged f) ↔ f ∈ ThreeSAT :=
  (PairClosure.close_exact _).trans (Occurrence.prepared_exact f)

theorem staged_poly : ComputableInPolyTime staged encCNF I :=
  PairClosure.asInstance_poly.comp (PairClosure.close_poly.comp Occurrence.prepared_poly)

def probeCap (cap : Nat) (f : CNF Nat) : Option Bool := solve cap (staged f)

def probe (f : CNF Nat) : Option Bool := automatic (staged f)

theorem probeCap_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : probeCap cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solve_exact found).trans (staged_exact f)

theorem probe_exact {f : CNF Nat} {b : Bool} (found : probe f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (automatic_exact found).trans (staged_exact f)

theorem probeCap_retains {cap : Nat} {f : CNF Nat} {b : Bool} (prior : Occurrence.probeCap cap f = some b) :
    probeCap cap f = some b :=
  withFallback_retains (query cap) (fun h => run_exact h) prior

theorem probe_retains {f : CNF Nat} {b : Bool} (prior : Occurrence.probe f = some b) :
    probe f = some b :=
  withFallback_retains adaptive (fun h => adaptive_exact h) prior

theorem probeCap_poly : ComputableInPolyTime (fun q : Nat × CNF Nat => probeCap q.1 q.2)
    (encPair U encCNF) O :=
  solve_poly.comp ((fst U encCNF).prod (staged_poly.comp (snd U encCNF)))

theorem probe_poly : ComputableInPolyTime probe encCNF O := automatic_poly.comp staged_poly

theorem P_eq_NP_if_total (total : ∀ f, ∃ b, probe f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probe f).getD false)
    (optionGetDWithInput probe_poly (const false)) _ enc
  intro f
  obtain ⟨b,found⟩ := total f
  simpa only [found, Option.getD_some] using (probe_exact found)

end BooleanWitnessAlgebra.Conditional.Syndrome.RePair
