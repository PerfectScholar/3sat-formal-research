import ResidualPhaseChoiceTernaryDenial

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial

open Cslib.Logic.PL
open BinaryAffine (Lit)
open Ternary (Entry)
open MatchingRefutationStore (Frame Query)

def outside (t : Entry) (d : Domain) : Bool :=
  d.2 != t.1.1 && d.2 != t.2.1.1 && d.2 != t.2.2.1

def constrain (rel : Relation) (t : Entry) (d : Domain) : Domain :=
  (d.1.filter (fun x => allowed rel t.1 (offer d x) &&
    allowed rel t.2.1 (offer d x) && allowed rel t.2.2 (offer d x)),d.2)

def query (s : State) (t : Entry) : Query :=
  (s.1.filter (outside t)).map (constrain s.2 t)

def compatible (rel : Relation) (t : Entry) : Bool :=
  decide (t.1.1 < t.2.1.1) && decide (t.2.1.1 < t.2.2.1) &&
    allowed rel t.1 t.2.1 && allowed rel t.1 t.2.2 && allowed rel t.2.1 t.2.2

def candidates (s : State) : List Entry :=
  ((TripleExtension.scopes s.1).flatMap Ternary.entries).filter (compatible s.2)

def deny (f : Frame) (t : Entry) : Bool :=
  let q := query f.1 t
  if MatchingRefutationStore.recalled f.2 q then true else MatchingRefutationStore.trial f.1.2 q

def discover (f : Frame) : List Entry := (candidates f.1).filter (deny f)

def augment (f : Frame) : State :=
  let bad := discover f
  if bad.isEmpty then f.1 else compile f.1 bad

def prepare (s : State) : State := augment (MatchingRefutationStore.sweep s)

def follow (s : State) : Option Bool :=
  (MatchingRefutationStore.follow (prepare s)).orElse fun _ => MatchingRefutationStore.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

set_option maxHeartbeats 3400000
set_option maxRecDepth 10000

theorem candidates_offered {s : State} {t : Entry} (live : t ∈ candidates s) : Offered s t := by
  obtain ⟨⟨a,b,c⟩,used,found⟩ := List.mem_flatMap.mp (List.mem_filter.mp live).1
  obtain ⟨ha,hb,hc,_,_⟩ := TripleExtension.scopes_exact.mp used
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := Ternary.entries_iff.mp found
  exact ⟨offer_mem ha hx,offer_mem hb hy,offer_mem hc hz⟩

theorem query_unique {s : State} (unique : Unique s) (t : Entry) : Unique (query s t,s.2) := by
  change (((s.1.filter (outside t)).map (constrain s.2 t)).map Prod.snd).Nodup
  rw [List.map_map]
  exact (List.filter_sublist.map Prod.snd).nodup unique

private theorem source {s : State} {t : Entry} {d : Domain} (hd : d ∈ query s t) :
    ∃ e ∈ s.1, e.2 ≠ t.1.1 ∧ e.2 ≠ t.2.1.1 ∧ e.2 ≠ t.2.2.1 ∧ d = constrain s.2 t e := by
  obtain ⟨e,used,rfl⟩ := List.mem_map.mp hd
  obtain ⟨he,away⟩ := List.mem_filter.mp used
  have sides : e.2 ≠ t.1.1 ∧ e.2 ≠ t.2.1.1 ∧ e.2 ≠ t.2.2.1 := by
    simpa [outside,and_assoc] using away
  exact ⟨e,he,sides.1,sides.2.1,sides.2.2,rfl⟩

theorem selected_triple_restricts {s : State} {w : Nat → Lit} {t : Entry}
    (fit : Fits s w) (live : Offered s t) (selected : ¬ Avoids w t) : Model (query s t,s.2) := by
  have h : w t.1.1 = t.1.2 ∧ w t.2.1.1 = t.2.1.2 ∧ w t.2.2.1 = t.2.2.2 := by
    simpa [Avoids] using selected
  have link {a : Choice} (ha : a ∈ options s.1) (read : w a.1 = a.2)
      {d : Domain} (hd : d ∈ s.1) (away : d.2 ≠ a.1) :
      allowed s.2 a (offer d (w d.2)) = true := by
    obtain ⟨p,hp,offered⟩ := List.mem_flatMap.mp ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp offered
    change w p.2 = x at read
    rw [← read]
    exact fit.2 p hp d hd away.symm
  refine ⟨w,?_,?_⟩
  · intro d hd
    obtain ⟨e,he,a,b,c,rfl⟩ := source hd
    exact List.mem_filter.mpr ⟨fit.1 e he,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨link live.1 h.1 he a,link live.2.1 h.2.1 he b⟩,
        link live.2.2 h.2.2 he c⟩⟩
  · intro d hd e he apart
    obtain ⟨p,hp,_,_,_,rfl⟩ := source hd
    obtain ⟨q,hq,_,_,_,rfl⟩ := source he
    simpa only [offer,constrain] using fit.2 p hp q hq apart

theorem denied_avoided {f : Frame} (unique : Unique f.1) (valid : MatchingRefutationStore.Valid f.1.2 f.2)
    {t : Entry} (live : Offered f.1 t) (denied : deny f t = true) {w : Nat → Lit} (fit : Fits f.1 w) :
    Avoids w t := by
  by_contra selected
  have localModel := selected_triple_restricts fit live selected
  dsimp only [deny] at denied
  split at denied
  · exact MatchingRefutationStore.recalled_sound valid ‹_› localModel
  · exact MatchingRefutationStore.trial_sound (query_unique unique t) denied localModel

theorem augment_exact {f : Frame} (unique : Unique f.1) (valid : MatchingRefutationStore.Valid f.1.2 f.2) :
    Unique (augment f) ∧ (Model (augment f) ↔ Model f.1) := by
  dsimp only [augment]
  split
  · exact ⟨unique,Iff.rfl⟩
  · have live (t : Entry) (used : t ∈ discover f) : Offered f.1 t :=
      candidates_offered (List.mem_filter.mp used).1
    refine ⟨compile_unique unique _, (compile_exact live).trans ⟨?_,?_⟩⟩
    · exact fun ⟨w,fit,_⟩ => ⟨w,fit.1,fit.2⟩
    · rintro ⟨w,chosen,links⟩
      refine ⟨w,⟨chosen,links⟩,fun t h => ?_⟩
      exact denied_avoided unique valid (live t h) (List.mem_filter.mp h).2 ⟨chosen,links⟩

theorem prepare_exact {s : State} (unique : Unique s) : Unique (prepare s) ∧ (Model (prepare s) ↔ Model s) := by
  obtain ⟨valid,cache,law⟩ := MatchingRefutationStore.sweep_exact unique
  obtain ⟨well,equiv⟩ := augment_exact valid cache
  exact ⟨well,equiv.trans law⟩

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  obtain ⟨well,law⟩ := prepare_exact unique
  cases h : MatchingRefutationStore.follow (prepare s) with
  | none => exact MatchingRefutationStore.follow_exact unique (by simpa [follow,h] using hit)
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

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial
