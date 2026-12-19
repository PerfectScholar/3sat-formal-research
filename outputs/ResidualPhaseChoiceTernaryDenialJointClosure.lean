import ResidualPhaseChoiceTernaryDenialClosure

/-! Pair feedback acts on the expanded witness state. Only deletions of
original edges and refuted original triples persist between rounds. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Ternary (Entry)
open MatchingRefutationStore (Frame Store)

abbrev Plan := List Domain × List Entry
abbrev Stage := Relation × List Entry

def original (p : Plan) (s : Stage) : State := (p.1,s.1)

def problem (p : Plan) (s : Stage) : Closure.Problem := (original p s,p.2)

def expanded (p : Plan) (s : Stage) : State := Closure.context (problem p s) s.2

def pairStage (p : Plan) (s : Stage) : Frame := MatchingRefutationStore.sweep (expanded p s)

def project (rel after : Relation) : Relation := rel.filter after.contains

def newReasons (f : Frame) (xs : List Entry) : Store :=
  MatchingRefutationStore.harvest f.1.2 f.2 (Closure.queries f.1 xs)

def keepTriples (f : Frame) (xs : List Entry) : List Entry :=
  let stored := newReasons f xs
  xs.filter fun t => !MatchingRefutationStore.recalled stored (query f.1 t)

def applyStage (f : Frame) (s : Stage) : Stage :=
  (project s.1 f.1.2,keepTriples f s.2)

def advance (p : Plan) (s : Stage) : Stage := applyStage (pairStage p s) s

def rank (s : Stage) : Nat := s.1.length + s.2.length

def close (p : Plan) (s : Stage) : Stage := (advance p)^[rank s] s

def prepare (s : State) : State :=
  let base := (MatchingRefutationStore.sweep s).1
  let bank := Closure.bank base
  let p : Plan := (base.1,bank)
  (pairStage p (close p (base.2,bank))).1

def follow (s : State) : Option Bool :=
  (MatchingRefutationStore.follow (prepare s)).orElse fun _ => Closure.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 3300000
set_option maxRecDepth 11000

theorem project_exact {old after : Relation} {a b : Choice} :
    allowed (project old after) a b = true ↔ allowed old a b = true ∧ allowed after a b = true := by
  simp [project,allowed,List.mem_filter,and_assoc,and_left_comm]

theorem keep_triples_sublist (f : Frame) (xs : List Entry) : (keepTriples f xs).Sublist xs :=
  List.filter_sublist

theorem advance_subsets (p : Plan) (s : Stage) :
    (advance p s).1.Sublist s.1 ∧ (advance p s).2.Sublist s.2 :=
  ⟨List.filter_sublist,keep_triples_sublist _ _⟩

theorem advance_decreases {p : Plan} {s : Stage} (changed : advance p s ≠ s) :
    rank (advance p s) < rank s := by
  obtain ⟨rel,triples⟩ := advance_subsets p s
  have a := rel.length_le
  have b := triples.length_le
  apply lt_of_le_of_ne (Nat.add_le_add a b)
  intro eq
  change (advance p s).1.length + (advance p s).2.length = s.1.length + s.2.length at eq
  exact changed (Prod.ext (rel.eq_of_length (by omega)) (triples.eq_of_length (by omega)))

theorem new_reasons_valid {f : Frame} (unique : Unique f.1) (valid : MatchingRefutationStore.Valid f.1.2 f.2)
    (xs : List Entry) : MatchingRefutationStore.Valid f.1.2 (newReasons f xs) := by
  apply MatchingRefutationStore.harvest_valid valid
  intro q listed
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
  exact query_unique unique t

theorem discarded_sound {f : Frame} (unique : Unique f.1) (valid : MatchingRefutationStore.Valid f.1.2 f.2)
    {xs : List Entry} {t : Entry} (present : t ∈ xs) (gone : t ∉ keepTriples f xs)
    (offered : Offered f.1 t) {w : Nat → Lit} (fit : Fits f.1 w) : Avoids w t := by
  have recalled : MatchingRefutationStore.recalled (newReasons f xs) (query f.1 t) = true := by
    apply Bool.eq_true_of_not_eq_false
    intro no
    exact gone (List.mem_filter.mpr ⟨present,by simp [no]⟩)
  have hit : deny (f.1,newReasons f xs) t = true := by simp [deny,recalled]
  exact denied_avoided (f := (f.1,newReasons f xs)) unique (new_reasons_valid unique valid xs) offered hit fit

private theorem old_offer_expanded {p : Plan} {s : Stage} {a : Choice}
    (live : a ∈ options p.1) : a ∈ options (expanded p s).1 := by
  obtain ⟨d,hd,which⟩ := List.mem_flatMap.mp live
  exact List.mem_flatMap.mpr ⟨d,List.mem_append_left _ hd,which⟩

private theorem equality_on_offers {ds : List Domain} {a : Choice} {v w : Nat → Lit}
    (agrees : ∀ d ∈ ds, v d.2 = w d.2) (live : a ∈ options ds) : v a.1 = w a.1 := by
  obtain ⟨d,hd,which⟩ := List.mem_flatMap.mp live
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp which
  exact agrees d hd

private theorem pair_witness {p : Plan} {s : Stage} (unique : Unique (original p s))
    (sound : Closure.Sound (problem p s) s.2) {w : Nat → Lit} (fit : Fits (original p s) w) :
    ∃ v, Fits (pairStage p s).1 v ∧ ∀ d ∈ p.1, v d.2 = w d.2 := by
  obtain ⟨v,valid,agrees⟩ := extend_witness fit (sound w fit)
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

theorem fixed_projections {p : Plan} {s : Stage} (stable : advance p s = s) :
    project s.1 (pairStage p s).1.2 = s.1 ∧ keepTriples (pairStage p s) s.2 = s.2 :=
  ⟨congrArg Prod.fst stable,congrArg Prod.snd stable⟩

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
  have uniqueExpanded : Unique (expanded p last) := compile_unique well _
  obtain ⟨well',_,finish⟩ := MatchingRefutationStore.sweep_exact uniqueExpanded
  exact ⟨well',finish.trans (encodes.trans (result.2.trans law))⟩

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  obtain ⟨well,law⟩ := prepare_exact unique
  cases h : MatchingRefutationStore.follow (prepare s) with
  | none => exact Closure.follow_exact unique (by simpa [follow,h] using hit)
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

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure
