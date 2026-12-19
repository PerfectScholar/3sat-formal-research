import ResidualPhaseChoiceTernaryDenialJointClosure

/-! A lower-arity exclusion absorbs a triple before conditioning. Already
learned triples need witness rows only while their three pairs are live. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Ternary (Entry)
open MatchingRefutationStore (Frame)

def viable (rel : Relation) (xs : List Entry) : List Entry :=
  xs.filter (TripleExtension.internal rel)

def active (p : Plan) (s : Stage) : List Entry :=
  viable s.1 (Closure.learned (problem p s) s.2)

def expanded (p : Plan) (s : Stage) : State := compile (original p s) (active p s)

def pairStage (p : Plan) (s : Stage) : Frame := MatchingRefutationStore.sweep (expanded p s)

def keepTriples (f : Frame) (xs : List Entry) : List Entry :=
  JointClosure.keepTriples f (viable f.1.2 xs)

def applyStage (f : Frame) (s : Stage) : Stage :=
  (project s.1 f.1.2,keepTriples f s.2)

def advance (p : Plan) (s : Stage) : Stage := applyStage (pairStage p s) s

def close (p : Plan) (s : Stage) : Stage := (advance p)^[rank s] s

def prepare (s : State) : State :=
  let base := (MatchingRefutationStore.sweep s).1
  let bank := Closure.bank base
  let p : Plan := (base.1,bank)
  (pairStage p (close p (base.2,bank))).1

def follow (s : State) : Option Bool :=
  (MatchingRefutationStore.follow (prepare s)).orElse fun _ => JointClosure.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 3500000
set_option maxRecDepth 11000

theorem viable_sublist (rel : Relation) (xs : List Entry) : (viable rel xs).Sublist xs :=
  List.filter_sublist

theorem active_sublist (p : Plan) (s : Stage) : (active p s).Sublist (Closure.learned (problem p s) s.2) :=
  viable_sublist _ _

theorem query_keys_subset (s : State) (xs : List Entry) :
    Closure.queries s (viable s.2 xs) ⊆ Closure.queries s xs := by
  intro q h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  exact List.mem_dedup.mpr (List.mem_map_of_mem ((viable_sublist s.2 xs).subset ht))

private theorem offer_source {ds : List Domain} {a : Choice} (live : a ∈ options ds) :
    ∃ d ∈ ds, ∃ x ∈ d.1, offer d x = a := by
  obtain ⟨d,hd,which⟩ := List.mem_flatMap.mp live
  obtain ⟨x,hx,equal⟩ := List.mem_map.mp which
  exact ⟨d,hd,x,hx,equal⟩

private theorem selected_coherent {s : State} {w : Nat → Lit} (fit : Fits s w)
    {a b : Choice} (ha : a ∈ options s.1) (hb : b ∈ options s.1)
    (selA : w a.1 = a.2) (selB : w b.1 = b.2) : ChoiceHelly.coherent s.2 a b = true := by
  by_cases idEq : a.1 = b.1
  · have valEq : a.2 = b.2 := selA.symm.trans (idEq ▸ selB)
    simp [ChoiceHelly.coherent,idEq,valEq]
  · obtain ⟨d,hd,x,_,rfl⟩ := offer_source ha
    obtain ⟨e,he,y,_,rfl⟩ := offer_source hb
    have apart : d.2 ≠ e.2 := idEq
    have votes := fit.2 d hd e he apart
    change w d.2 = x at selA
    change w e.2 = y at selB
    rw [selA,selB] at votes
    simpa only [ChoiceHelly.coherent,offer,beq_iff_eq,apart,ite_false] using votes

theorem covered_avoided {s : State} {t : Entry} {w : Nat → Lit}
    (offered : Offered s t) (covered : TripleExtension.internal s.2 t = false)
    (fit : Fits s w) : Avoids w t := by
  by_contra selection
  have chosen : w t.1.1 = t.1.2 ∧ w t.2.1.1 = t.2.1.2 ∧ w t.2.2.1 = t.2.2.2 := by
    simpa [Avoids] using selection
  have a := selected_coherent fit offered.1 offered.2.1 chosen.1 chosen.2.1
  have b := selected_coherent fit offered.1 offered.2.2 chosen.1 chosen.2.2
  have c := selected_coherent fit offered.2.1 offered.2.2 chosen.2.1 chosen.2.2
  simp [TripleExtension.internal,a,b,c] at covered

theorem covered_persists {old new : Relation} (sub : new.Sublist old) {t : Entry}
    (covered : TripleExtension.internal old t = false) : TripleExtension.internal new t = false := by
  have lift {a b : Choice} (ok : ChoiceHelly.coherent new a b = true) :
      ChoiceHelly.coherent old a b = true := by
    by_cases same : a.1 = b.1
    · simpa [ChoiceHelly.coherent,same] using ok
    · exact (by simpa [ChoiceHelly.coherent,same] using
        (allowed_sublist sub (by simpa [ChoiceHelly.coherent,same] using ok)))
  apply Bool.eq_false_iff.mpr
  intro alive
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp alive
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  have before : TripleExtension.internal old t = true := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨lift a,lift b⟩,lift c⟩
  exact Bool.false_ne_true (covered.symm.trans before)

theorem avoids_viable_iff {s : State} {xs : List Entry} {w : Nat → Lit}
    (offered : ∀ t ∈ xs, Offered s t) (fit : Fits s w) :
    (∀ t ∈ viable s.2 xs, Avoids w t) ↔ (∀ t ∈ xs, Avoids w t) := by
  constructor
  · intro safe t live
    by_cases still : TripleExtension.internal s.2 t = true
    · exact safe t (List.mem_filter.mpr ⟨live,still⟩)
    · exact covered_avoided (offered t live) (Bool.eq_false_iff.mpr still) fit
  · exact fun h t found => h t ((viable_sublist s.2 xs).subset found)

theorem compiled_absorption_exact {s : State} {xs : List Entry} (offered : ∀ t ∈ xs, Offered s t) :
    Model (compile s (viable s.2 xs)) ↔ Model (compile s xs) := by
  rw [compile_exact (fun t h => offered t ((viable_sublist _ _).subset h)),compile_exact offered]
  exact exists_congr (fun w => ⟨fun ⟨fit,h⟩ => ⟨fit,(avoids_viable_iff offered fit).mp h⟩,
    fun ⟨fit,h⟩ => ⟨fit,(avoids_viable_iff offered fit).mpr h⟩⟩)

theorem compiled_row_count (s : State) (xs : List Entry) :
    (compile s xs).1.length = s.1.length + xs.length := by
  change (s.1 ++ newRows (numbered s.1 xs)).length = _
  simp [newRows,numbered]

theorem covered_strictly_saves_row {s : State} {xs : List Entry} {t : Entry} (live : t ∈ xs)
    (covered : TripleExtension.internal s.2 t = false) :
    (compile s (viable s.2 xs)).1.length < (compile s xs).1.length := by
  rw [compiled_row_count,compiled_row_count]
  exact Nat.add_lt_add_left (List.length_filter_lt_length_iff_exists.mpr ⟨t,live,Bool.eq_false_iff.mp covered⟩) _

theorem covered_skips_query {f : Frame} {xs : List Entry} {t : Entry}
    (covered : TripleExtension.internal f.1.2 t = false) : t ∉ viable f.1.2 xs := by
  intro yes
  exact Bool.false_ne_true (covered.symm.trans (List.mem_filter.mp yes).2)

theorem keep_triples_sublist (f : Frame) (xs : List Entry) : (keepTriples f xs).Sublist xs :=
  (JointClosure.keep_triples_sublist _ _).trans (viable_sublist _ _)

theorem advance_subsets (p : Plan) (s : Stage) :
    (advance p s).1.Sublist s.1 ∧ (advance p s).2.Sublist s.2 :=
  ⟨List.filter_sublist,keep_triples_sublist _ _⟩

theorem advance_decreases {p : Plan} {s : Stage} (changed : advance p s ≠ s) :
    rank (advance p s) < rank s := by
  obtain ⟨rel,triples⟩ := advance_subsets p s
  apply lt_of_le_of_ne (Nat.add_le_add rel.length_le triples.length_le)
  intro eq
  change (advance p s).1.length + (advance p s).2.length = s.1.length + s.2.length at eq
  have a := rel.length_le
  have b := triples.length_le
  exact changed (Prod.ext (rel.eq_of_length (by omega)) (triples.eq_of_length (by omega)))

theorem discarded_sound {f : Frame} (unique : Unique f.1) (valid : MatchingRefutationStore.Valid f.1.2 f.2)
    {xs : List Entry} {t : Entry} (present : t ∈ xs) (gone : t ∉ keepTriples f xs)
    (offered : Offered f.1 t) {w : Nat → Lit} (fit : Fits f.1 w) : Avoids w t := by
  by_cases live : TripleExtension.internal f.1.2 t = true
  · exact JointClosure.discarded_sound unique valid (List.mem_filter.mpr ⟨present,live⟩) gone offered fit
  · exact covered_avoided offered (Bool.eq_false_iff.mpr live) fit

private theorem old_offer_expanded {p : Plan} {s : Stage} {a : Choice}
    (live : a ∈ options p.1) : a ∈ options (expanded p s).1 := by
  obtain ⟨d,hd,which⟩ := List.mem_flatMap.mp live
  exact List.mem_flatMap.mpr ⟨d,List.mem_append_left _ hd,which⟩

private theorem equality_on_offers {ds : List Domain} {a : Choice} {v w : Nat → Lit}
    (agrees : ∀ d ∈ ds, v d.2 = w d.2) (live : a ∈ options ds) : v a.1 = w a.1 := by
  obtain ⟨d,hd,_,_,rfl⟩ := offer_source live
  exact agrees d hd

private theorem pair_witness {p : Plan} {s : Stage} (unique : Unique (original p s))
    (sound : Closure.Sound (problem p s) s.2) {w : Nat → Lit} (fit : Fits (original p s) w) :
    ∃ v, Fits (pairStage p s).1 v ∧ ∀ d ∈ p.1, v d.2 = w d.2 := by
  have safe : ∀ t ∈ active p s, Avoids w t := fun t h => sound w fit t ((active_sublist p s).subset h)
  obtain ⟨v,valid,agrees⟩ := extend_witness fit safe
  have expandedFits : Fits (expanded p s) v := valid
  have well : Unique (expanded p s) := compile_unique unique _
  have rows : (pairStage p s).1.1 = (expanded p s).1 := MatchingRefutationStore.sweep_rows _
  exact ⟨v,⟨by rw [rows]; exact expandedFits.1,MatchingRefutationStore.sweep_links well expandedFits.1 expandedFits.2⟩,
    agrees⟩

private theorem earlier_fits {p : Plan} {s : Stage} {w : Nat → Lit}
    (fitted : Fits (original p (advance p s)) w) : Fits (original p s) w := by
  refine ⟨fitted.1,?_⟩
  intro d hd e he apart
  exact (project_exact.mp (fitted.2 d hd e he apart)).1

theorem kept_original_witness {p : Plan} {s : Stage} (unique : Unique (original p s))
    (sound : Closure.Sound (problem p s) s.2) {w : Nat → Lit} (fit : Fits (original p s) w) :
    Fits (original p (advance p s)) w := by
  obtain ⟨v,inPair,same⟩ := pair_witness unique sound fit
  have rows : (pairStage p s).1.1 = (expanded p s).1 := MatchingRefutationStore.sweep_rows _
  have fromOriginal {d : Domain} (hd : d ∈ p.1) : d ∈ (pairStage p s).1.1 := by
    rw [rows]
    exact List.mem_append_left _ hd
  refine ⟨fit.1,?_⟩
  intro d hd e he apart
  apply project_exact.mpr
  refine ⟨fit.2 d hd e he apart,?_⟩
  simpa only [same d hd,same e he] using inPair.2 d (fromOriginal hd) e (fromOriginal he) apart

theorem advance_sound {p : Plan} {s : Stage} (unique : Unique (original p s))
    (offered : ∀ t ∈ p.2, Offered (original p s) t)
    (old : Closure.Sound (problem p s) s.2) :
    Closure.Sound (problem p (advance p s)) (advance p s).2 := by
  intro w chosen t fromLearned
  obtain ⟨listed,missing⟩ := List.mem_filter.mp fromLearned
  have originalFit := earlier_fits chosen
  by_cases pending : t ∈ s.2
  · obtain ⟨v,inPair,same⟩ := pair_witness unique old originalFit
    have well : Unique (expanded p s) := compile_unique unique _
    obtain ⟨uniquePair,valid,_⟩ := MatchingRefutationStore.sweep_exact well
    have gone : t ∉ keepTriples (pairStage p s) s.2 := by
      change (!(keepTriples (pairStage p s) s.2).contains t) = true at missing
      simpa using missing
    have base := offered t listed
    have rows : (pairStage p s).1.1 = (expanded p s).1 := MatchingRefutationStore.sweep_rows _
    have live : Offered (pairStage p s).1 t := by
      unfold Offered
      rw [rows]
      exact ⟨old_offer_expanded base.1,old_offer_expanded base.2.1,old_offer_expanded base.2.2⟩
    have avoids := discarded_sound uniquePair valid pending gone live inPair
    simpa only [Avoids,equality_on_offers same base.1,equality_on_offers same base.2.1,
      equality_on_offers same base.2.2] using avoids
  · exact old w originalFit t (List.mem_filter.mpr ⟨listed,by simp [pending]⟩)

theorem advance_exact {p : Plan} {s : Stage} (unique : Unique (original p s))
    (sound : Closure.Sound (problem p s) s.2) :
    Model (original p (advance p s)) ↔ Model (original p s) := by
  constructor
  · rintro ⟨w,entries,links⟩
    exact ⟨w,earlier_fits ⟨entries,links⟩⟩
  · rintro ⟨w,entries,links⟩
    exact ⟨w,kept_original_witness unique sound ⟨entries,links⟩⟩

theorem close_exact {p : Plan} {s : Stage} (unique : Unique (original p s))
    (offered : ∀ t ∈ p.2, Offered (original p s) t)
    (sound : Closure.Sound (problem p s) s.2) :
    Closure.Sound (problem p (close p s)) (close p s).2 ∧
      (Model (original p (close p s)) ↔ Model (original p s)) := by
  have iter (n : Nat) :
      Closure.Sound (problem p ((advance p)^[n] s)) ((advance p)^[n] s).2 ∧
        (Model (original p ((advance p)^[n] s)) ↔ Model (original p s)) := by
    induction n with
    | zero => exact ⟨sound,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨advance_sound unique offered ih.1,(advance_exact (p := p) (s := (advance p)^[n] s) unique ih.1).trans ih.2⟩
  exact iter _

theorem close_fixed (p : Plan) (s : Stage) : advance p (close p s) = close p s := by
  have stop (n : Nat) (t : Stage) (fuel : rank t ≤ n) :
      advance p ((advance p)^[n] t) = (advance p)^[n] t := by
    induction n generalizing t with
    | zero =>
      change advance p t = t
      by_contra changed
      have strict := advance_decreases changed
      omega
    | succ n ih =>
      by_cases stable : advance p t = t
      · rw [Function.iterate_fixed stable,stable]
      · rw [Function.iterate_succ_apply]
        have strict := advance_decreases stable
        exact ih _ (by omega)
  exact stop _ s le_rfl

theorem prepare_exact {s : State} (unique : Unique s) : Unique (prepare s) ∧ (Model (prepare s) ↔ Model s) := by
  let base := (MatchingRefutationStore.sweep s).1
  let bank := Closure.bank base
  let p : Plan := (base.1,bank)
  let init : Stage := (base.2,bank)
  let last := close p init
  obtain ⟨well,_,law⟩ := MatchingRefutationStore.sweep_exact unique
  have offered : ∀ t ∈ p.2, Offered (original p init) t := fun _ h => Closure.bank_offered h
  have sound : Closure.Sound (problem p init) init.2 := by
    intro _ _ t present
    obtain ⟨inBank,missing⟩ := List.mem_filter.mp present
    change t ∈ bank at inBank
    change (!bank.contains t) = true at missing
    simp [inBank] at missing
  have result := close_exact (p := p) (s := init) well offered sound
  have encodes := Closure.context_exact (p := problem p last) offered result.1
  have eq : Model (expanded p last) ↔ Model (Closure.context (problem p last) last.2) :=
    compiled_absorption_exact (fun _ h => offered _ ((Closure.learned_sublist _ _).subset h))
  have uniqueExpanded : Unique (expanded p last) := compile_unique well _
  obtain ⟨well',_,finish⟩ := MatchingRefutationStore.sweep_exact uniqueExpanded
  exact ⟨well',finish.trans (eq.trans (encodes.trans (result.2.trans law)))⟩

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  obtain ⟨well,law⟩ := prepare_exact unique
  cases h : MatchingRefutationStore.follow (prepare s) with
  | none => exact JointClosure.follow_exact unique (by simpa [follow,h] using hit)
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

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption
