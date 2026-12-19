import ResidualPhaseChoiceTernaryDenialDiscover

/-! Close the fixed catalogue of original triples under refutation. Witness
rows participate in queries, but cannot add candidates to the catalogue. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Closure

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Ternary (Entry)
open MatchingRefutationStore (Query Store)

abbrev Problem := State × List Entry

def bank (s : State) : List Entry := (candidates s).dedup

def learned (p : Problem) (remaining : List Entry) : List Entry :=
  p.2.filter fun t => !remaining.contains t

def context (p : Problem) (remaining : List Entry) : State :=
  compile p.1 (learned p remaining)

def queries (s : State) (remaining : List Entry) : List Query :=
  (remaining.map (query s)).dedup

def reasons (s : State) (remaining : List Entry) : Store :=
  MatchingRefutationStore.harvest s.2 [] (queries s remaining)

def refineBank (s : State) (remaining : List Entry) : List Entry :=
  let checked := reasons s remaining
  remaining.filter fun t => !MatchingRefutationStore.recalled checked (query s t)

def advance (p : Problem) (remaining : List Entry) : List Entry :=
  refineBank (context p remaining) remaining

def close (p : Problem) : List Entry := (advance p)^[p.2.length] p.2

def prepare (s : State) : State :=
  let base := (MatchingRefutationStore.sweep s).1
  let p : Problem := (base,bank base)
  context p (close p)

def follow (s : State) : Option Bool :=
  (MatchingRefutationStore.follow (prepare s)).orElse fun _ => TernaryDenial.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

def Sound (p : Problem) (remaining : List Entry) : Prop :=
  ∀ w, Fits p.1 w → ∀ t ∈ learned p remaining, Avoids w t

set_option maxHeartbeats 3100000
set_option maxRecDepth 10000

theorem bank_offered {s : State} {t : Entry} (h : t ∈ bank s) : Offered s t :=
  candidates_offered (List.mem_dedup.mp h)

theorem learned_sublist (p : Problem) (remaining : List Entry) : (learned p remaining).Sublist p.2 :=
  List.filter_sublist

theorem context_row_bound (p : Problem) (remaining : List Entry) :
    (context p remaining).1.length ≤ p.1.1.length + p.2.length := by
  change (p.1.1 ++ newRows (numbered p.1.1 (learned p remaining))).length ≤ _
  rw [List.length_append]
  change p.1.1.length + ((learned p remaining).zipIdx (cutoff p.1.1) |>.map
    (fun t => (selector,t.2))).length ≤ _
  simp only [List.length_map,List.length_zipIdx]
  exact Nat.add_le_add_left (learned_sublist p remaining).length_le _

theorem advance_sublist (p : Problem) (remaining : List Entry) : (advance p remaining).Sublist remaining :=
  List.filter_sublist

theorem advance_decreases {p : Problem} {remaining : List Entry} (change_ : advance p remaining ≠ remaining) :
    (advance p remaining).length < remaining.length := by
  apply lt_of_le_of_ne (advance_sublist p remaining).length_le
  intro eq
  exact change_ ((advance_sublist p remaining).eq_of_length eq)

theorem reasons_valid {s : State} (unique : Unique s) (remaining : List Entry) :
    MatchingRefutationStore.Valid s.2 (reasons s remaining) := by
  apply MatchingRefutationStore.harvest_valid (by simp [MatchingRefutationStore.Valid])
  intro q included
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp included)
  exact query_unique unique t

private theorem old_offer_preserved {s : State} {bad : List Entry} {a : Choice}
    (live : a ∈ options s.1) : a ∈ options (compile s bad).1 := by
  obtain ⟨d,hd,withChoice⟩ := List.mem_flatMap.mp live
  exact List.mem_flatMap.mpr ⟨d,List.mem_append_left _ hd,withChoice⟩

private theorem agrees_on_triple {s : State} {t : Entry} (live : Offered s t) {v w : Nat → Lit}
    (same : ∀ d ∈ s.1, v d.2 = w d.2) : Avoids v t ↔ Avoids w t := by
  have agrees {a : Choice} (h : a ∈ options s.1) : v a.1 = w a.1 := by
    obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    exact same d hd
  simp only [Avoids,agrees live.1,agrees live.2.1,agrees live.2.2]

theorem advance_sound {p : Problem} (unique : Unique p.1) (available : ∀ t ∈ p.2, Offered p.1 t)
    {remaining : List Entry} (sound : Sound p remaining) :
    Sound p (advance p remaining) := by
  intro w fit t listed
  have original : t ∈ p.2 := (List.mem_filter.mp listed).1
  have offered := available t original
  by_cases present : t ∈ remaining
  · obtain ⟨v,expanded,same⟩ := extend_witness fit (sound w fit)
    let s := context p remaining
    let store := reasons s remaining
    have prior : Unique s := compile_unique unique _
    have valid : MatchingRefutationStore.Valid s.2 store := reasons_valid prior _
    have plausible : Offered s t :=
      ⟨old_offer_preserved offered.1,old_offer_preserved offered.2.1,old_offer_preserved offered.2.2⟩
    have known : MatchingRefutationStore.recalled store (query s t) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro forgotten
      have kept : t ∈ advance p remaining := List.mem_filter.mpr ⟨present,by
        change (!MatchingRefutationStore.recalled store (query s t)) = true
        simp [forgotten]⟩
      have missing := (List.mem_filter.mp listed).2
      change (!(advance p remaining).contains t) = true at missing
      have notKept : t ∉ advance p remaining := by simpa using missing
      exact notKept kept
    have recorded : deny (s,store) t = true := by simp [deny,known]
    exact (agrees_on_triple offered same).mp (denied_avoided prior valid plausible recorded expanded)
  · exact sound w fit t (List.mem_filter.mpr ⟨original,by simp [present]⟩)

theorem close_sound {p : Problem} (unique : Unique p.1) (available : ∀ t ∈ p.2, Offered p.1 t) :
    Sound p (close p) := by
  have iterative (n : Nat) : Sound p ((advance p)^[n] p.2) := by
    induction n with
    | zero =>
      intro w fit t found
      obtain ⟨live,miss⟩ := List.mem_filter.mp found
      simp [live] at miss
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_sound unique available ih
  exact iterative _

theorem close_fixed (p : Problem) : advance p (close p) = close p := by
  have stop (n : Nat) (xs : List Entry) (fuel : xs.length ≤ n) :
      advance p ((advance p)^[n] xs) = (advance p)^[n] xs := by
    induction n generalizing xs with
    | zero =>
      have nil : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
      subst xs
      rfl
    | succ n ih =>
      by_cases same : advance p xs = xs
      · rw [Function.iterate_fixed same,same]
      · rw [Function.iterate_succ_apply]
        have strict := advance_decreases same
        exact ih _ (by omega)
  exact stop _ p.2 le_rfl

theorem context_exact {p : Problem} {remaining : List Entry}
    (available : ∀ t ∈ p.2, Offered p.1 t) (sound : Sound p remaining) :
    Model (context p remaining) ↔ Model p.1 := by
  refine (compile_exact (fun t h => available t ((learned_sublist p remaining).subset h))).trans ⟨?_,?_⟩
  · exact fun ⟨w,fit,_⟩ => ⟨w,fit.1,fit.2⟩
  · rintro ⟨w,chosen,edges⟩
    exact ⟨w,⟨chosen,edges⟩,sound w ⟨chosen,edges⟩⟩

theorem prepare_exact {s : State} (unique : Unique s) : Unique (prepare s) ∧ (Model (prepare s) ↔ Model s) := by
  let base := (MatchingRefutationStore.sweep s).1
  let p : Problem := (base,bank base)
  obtain ⟨well,_,law⟩ := MatchingRefutationStore.sweep_exact unique
  have available : ∀ t ∈ p.2, Offered p.1 t := fun _ h => bank_offered h
  exact ⟨compile_unique well _,(context_exact available (close_sound well available)).trans law⟩

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  obtain ⟨well,law⟩ := prepare_exact unique
  cases h : MatchingRefutationStore.follow (prepare s) with
  | none => exact TernaryDenial.follow_exact unique (by simpa [follow,h] using hit)
  | some bit =>
    have eq : bit = b := by simpa [follow,h] using hit
    exact eq ▸ (MatchingRefutationStore.follow_exact well h).trans (not_congr law)

theorem run_exact {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : Clause Nat} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped ns rows) {b : Bool}
    (hit : run (BinaryAffine.summary base ns) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base ns
  have no := BinaryAffine.summary_blocks_iff width (names := ns) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff width (names := ns) (pins := []) (by simp)
  by_cases blocked : BinaryAffine.blocked table [] = true
  · have eq : b = true := by simpa [run,table,blocked] using hit.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,core,_⟩ =>
      no.mp blocked ⟨a,core,by simp [BoundaryStates.Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blocked)
    have done : follow (start table rows) = some b := by
      change (if BinaryAffine.blocked table [] then some true else follow (start table rows)) = some b at hit
      rwa [ite_eq_right blocked] at hit
    exact (follow_exact (start_unique table rows) done).trans (not_congr (start_exact width ⟨a,core⟩ scope))

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Closure
