import AffineConditionalSyndromeSupportPeel

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SupportPeel

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev S := encList N
private abbrev E := encPair R U
private abbrev ES := encList E
private abbrev O := encOption B

private theorem names_poly : ComputableInPolyTime (fun c : Clause Nat => c.map Prod.fst) R S :=
  map (fst N B)

theorem scope_poly : ComputableInPolyTime scope R S :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp names_poly

theorem pins_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => pins p.1 p.2) (encPair S R) S :=
  filterWithInput (fst S R)
    (contains (names_poly.comp (fst (encPair S R) N).snd') (snd (encPair S R) N))

private theorem charge_poly : ComputableInPolyTime charge U N := by
  have equal (n : Nat) : ComputableInPolyTime (fun m => decide (m = n)) U B :=
    decide_eq' id' (const n)
  apply ((equal 0).ite (const (encOut := N) 0)
    ((equal 1).ite (const 4) ((equal 2).ite (const 2) (const 1)))).of_enc_eq
  intro n
  simp [charge]

theorem costs_poly : ComputableInPolyTime (fun p : List Nat × Rows => costs p.1 p.2) (encPair S ES) (encList N) := by
  let count := (length_list N).comp pins_poly
  let Q := encPair S ES
  let amount := charge_poly.comp (count.comp ((fst Q E).fst'.prod (snd Q E).fst'))
  exact mapWithInput (snd S ES) amount

theorem eligible_poly : ComputableInPolyTime (fun p : List Nat × Rows => eligible p.1 p.2) (encPair S ES) B := by
  let width := (length_list N).comp (fst S ES)
  let total := binary_sum.comp costs_poly
  exact bool_and' (unary_le' width (const 3)) (binary_lt' total (const 8))

private theorem erase_poly : ComputableInPolyTime (fun p : List Nat × Rows => erase p.1 p.2) (encPair S ES) ES := by
  let Q := encPair S ES
  let cut := pins_poly.comp ((fst Q E).fst'.prod (snd Q E).fst')
  exact filterWithInput (snd S ES) ((listIsEmpty' N).comp cut)

private theorem candidate_poly : ComputableInPolyTime (fun p : Rows × Row => candidate p.1 p.2) (encPair ES E) B := by
  let names := scope_poly.comp (snd ES E).fst'
  exact bool_and' (bool_not.comp ((listIsEmpty' N).comp names))
    (eligible_poly.comp (names.prod (fst ES E)))

theorem step_poly : ComputableInPolyTime step ES ES := by
  let found := findWithInput (test := candidate) id' candidate_poly
  let value := scope_poly.comp (snd ES E).fst'
  exact optionElimWithInput (body := fun (rs : Rows) (r : Row) => erase (scope r.1) rs)
    found id' (erase_poly.comp (value.prod (fst ES E)))

theorem close_poly : ComputableInPolyTime close ES ES :=
  (iterate_spec (length_list E) id' step_poly (fun rs _ out => out.Sublist rs)
    (fun _ => List.Sublist.refl _) (fun _ _ out _ h => (step_sublist out).trans h)
    (size := fun rs => (ES rs).length) PolyBounded.self
    (fun _ _ _ _ h => length_encList_sublist E h)).1

theorem remaining_poly : ComputableInPolyTime remaining C C :=
  (map (fst R U)).comp (close_poly.comp (zipIdx R))

private def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthTest_exact (f : CNF Nat) : widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthTest,List.all_eq_true]

private theorem widthTest_poly : ComputableInPolyTime widthTest C B :=
  allWithInput id' ((unary_le' (length_list L) (const 3)).comp (snd C R))

private theorem threeSAT_equiv {f : CNF Nat} (wide : widthTest f = true) :
    remaining f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have width := (widthTest_exact f).mp wide
  change ((∀ r ∈ remaining f, r.length ≤ 3) ∧ (remaining f).Satisfiable) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  rw [remaining_sat]
  exact ⟨fun h => ⟨width,h.2⟩,fun h => ⟨fun r hr => width r ((remaining_sublist f).subset hr),h.2⟩⟩

def recognizes (f : CNF Nat) : Bool := widthTest f && MatchedFibre.matched (remaining f)

theorem recognizes_poly : ComputableInPolyTime recognizes C B :=
  bool_and' widthTest_poly (MatchedFibre.matched_poly.comp remaining_poly)

theorem recognizes_full {f : CNF Nat} (hit : recognizes f = true) (z : Word (Occurrence.marks f).length) :
    z ∈ choices (Occurrence.marks f).length (Occurrence.variableBlocks f ++ Occurrence.clauseBlocks f) :=
  remaining_representatives_full ((widthTest_exact f).mp (Bool.and_eq_true_iff.mp hit).1)
    ((MatchedFibre.matched_exact _).mp (Bool.and_eq_true_iff.mp hit).2) z

abbrev Query := MatchedFibre.Query
abbrev encQuery := MatchedFibre.encQuery

def probeSyndrome (q : Query) : Option Bool :=
  if decide (q.2.length = (Occurrence.marks q.1).length) && recognizes q.1 then some true else none

theorem probeSyndrome_exact {q : Query} {b : Bool} (out : probeSyndrome q = some b) :
    b = true ↔ ofList q.2.length q.2 ∈ choices q.2.length
      (Occurrence.variableBlocks q.1 ++ Occurrence.clauseBlocks q.1) := by
  unfold probeSyndrome at out
  split at out
  · rename_i found
    cases out
    obtain ⟨len,complete⟩ := Bool.and_eq_true_iff.mp found
    rw [of_decide_eq_true len]
    exact ⟨fun _ => recognizes_full complete _,fun _ => rfl⟩
  · contradiction

attribute [local irreducible] recognizes Occurrence.marks

theorem probeSyndrome_poly : ComputableInPolyTime probeSyndrome encQuery O := by
  let M := encPair U (encPair U L)
  let formula := fst C encBits
  let bits := snd C encBits
  let n := (length_list M).comp (Occurrence.marks_poly.comp formula)
  let rightWidth := decide_eq' (length_bits.comp bits) n
  exact (bool_and' rightWidth (recognizes_poly.comp formula)).ite
    (const (encOut := O) (some true)) (const none)

def probe (f : CNF Nat) : Option Bool :=
  if widthTest f then (MatchedFibre.probeMatched (remaining f)).orElse (fun _ => MatchedFibre.probeMatched f)
    else some false

theorem probe_exact {f : CNF Nat} {b : Bool} (hit : probe f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases wide : widthTest f with
  | false =>
    simp [probe,wide] at hit
    subst b
    constructor
    · intro impossible
      cases impossible
    · intro hf
      have yes := (widthTest_exact f).mpr hf.1
      simp [wide] at yes
  | true =>
    cases first : MatchedFibre.probeMatched (remaining f) with
    | none => exact MatchedFibre.probeMatched_exact (by simpa [probe,wide,first] using hit)
    | some v =>
      have out : MatchedFibre.probeMatched (remaining f) = some b := by simpa [probe,wide,first] using hit
      exact (MatchedFibre.probeMatched_exact out).trans (threeSAT_equiv wide)

theorem probe_poly : ComputableInPolyTime probe C O := by
  have first := MatchedFibre.probeMatched_poly.comp remaining_poly
  have both := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    first MatchedFibre.probeMatched_poly ((optionSome B).comp (snd C B))
  apply (widthTest_poly.ite both (const (some false))).of_enc_eq
  intro f
  cases wide : widthTest f <;> cases hit : MatchedFibre.probeMatched (remaining f) <;>
    simp [probe,wide,hit]

theorem P_eq_NP_if_peel_total (total : ∀ f, ∃ b, probe f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probe f).getD false)
    (optionGetDWithInput probe_poly (const false)) _ enc
  intro f
  obtain ⟨b,out⟩ := total f
  simpa only [out,Option.getD_some] using (probe_exact out)

end BooleanWitnessAlgebra.Conditional.Syndrome.SupportPeel
