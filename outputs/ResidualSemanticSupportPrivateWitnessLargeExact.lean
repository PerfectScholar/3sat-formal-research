import ResidualSemanticSupportPrivateWitnessLarge
import ResidualSemanticSupportPrivateWitnessPhaseEntry

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_outside)
open PairProjectionSupport (masks masks_capture)
open PhaseJoin.Cofactor.HornBlock.Orientation (Renamable)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

theorem make_total_for_keys {k : Nat} {req : TableInput}
    (easy : ∀ g ∈ keys req, binary g = true ∨ Renamable g ∨ g.distinctVars.length ≤ k) :
    (make k req).isSome = true := by
  cases share : orient (keys req).flatten with
  | some m => exact common_orientation_success share
  | none =>
    have allSuccess (g : CNF Nat) (used : g ∈ keys req) : (dispatch k none g).isSome = true := by
      rcases easy g used with b | horn | cap
      · simp [dispatch,localQuery,b]
      · obtain ⟨m,find⟩ := Option.isSome_iff_exists.mp ((orient_complete g).mpr horn)
        by_cases b : binary g = true <;> simp [dispatch,localQuery,b,find]
      · by_cases b : binary g = true
        · simp [dispatch,localQuery,b]
        · cases h : orient g <;> simp [dispatch,localQuery,b,h,cap]
    have full : (save k none (keys req)).length = (keys req).length := by
      rw [← List.length_map (f := Prod.fst),save_keys]
      rw [List.filter_eq_self.mpr allSuccess]
    simp [make,share,full]

def CacheValid (req : TableInput) (p : Profile) : Prop :=
  p.1 = req ∧ ∀ g ∈ keys req, Correct g (lookup p.2 g)

theorem make_valid {k : Nat} {req : TableInput} {p : Profile} (hit : make k req = some p) :
    CacheValid req p := ⟨make_input hit,fun _ hg => make_lookup hit hg⟩

private theorem correct_phase {req : TableInput} {p : Profile} {word : Names}
    (cert : CacheValid req p) (used : word ∈ masks 3 req.2.1) :
    Correct (slice req.2.2 word req.1) (outcomes p word) := by
  change Correct (slice req.2.2 word req.1) (lookup p.2 (slice p.1.2.2 word p.1.1))
  rw [cert.1]
  exact cert.2 _ (List.mem_dedup.mpr (List.mem_map_of_mem used))

theorem summary_of_cache {budget : Nat} {req : TableInput} {p : Profile}
    (cert : CacheValid req p) (bound : req.2.2.length ≤ budget) :
    summary p = summary (inspect budget req) := by
  change ((masks 3 p.1.2.1).filter _).map (block p.1.2.1) =
    ((masks 3 req.2.1).filter _).map (block req.2.1)
  rw [cert.1]
  congr 1
  apply List.filter_congr
  intro word used
  have eq := (correct_iff_sat (correct_phase cert used)).trans (outcomes_exact used bound).symm
  have same := Bool.eq_iff_iff.mpr eq
  exact congrArg Bool.not same

theorem lift_of_cache {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (cert : CacheValid (localRows f q.2,q) p) {a w : Names}
    (done : lift p a = some w) :
    (localRows f q.2).eval w.contains = true ∧ ∀ v ∉ q.2,w.contains v = a.contains v := by
  let word := q.1.filter a.contains
  have listed : word ∈ masks 3 q.1 := masks_capture 3 _ _ size
  unfold lift at done
  rw [cert.1] at done
  change (outcomes p word).map (fun model => paste q.2 model a) = some w at done
  obtain ⟨m,found,rfl⟩ := Option.map_eq_some_iff.mp done
  have solved := correct_phase cert listed
  rw [found] at solved
  have localModel := (slice_exact q.2 word (localRows f q.2) m.contains).mp solved
  refine ⟨?_,fun v off => by rw [paste_on,ite_eq_right off]⟩
  have agree : (localRows f q.2).eval (paste q.2 m a).contains =
      (localRows f q.2).eval (patch q.2 word m.contains) := by
    apply CNF.eval_congr
    intro v hv
    rw [paste_on,patch]
    by_cases on : v ∈ q.2
    · simp [on]
    · obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp hv
      have atPort := ((layout_exact.mp valid).2.2.2 r hr (v,b) seen).resolve_left on
      simp [on,word,atPort]
  exact agree.trans localModel

theorem lift_ready_of_cache {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (cert : CacheValid (localRows f q.2,q) p) (a : Names) :
    (lift p a).isSome = true ↔ (summary p).eval a.contains = true := by
  let req : TableInput := (localRows f q.2,q)
  let word := q.1.filter a.contains
  let prior := inspect f.distinctVars.length req
  have listed : word ∈ masks 3 q.1 := masks_capture 3 _ _ size
  have cap := (layout_exact.mp valid).2.1
  rw [summary_of_cache cert cap,← lift_accepts size valid a]
  have agree := (correct_iff_sat (correct_phase cert listed)).trans (outcomes_exact listed cap).symm
  unfold lift
  rw [cert.1]
  change (((outcomes p word).map _).isSome = true) ↔
    (((outcomes prior word).map _).isSome = true)
  simpa only [Option.isSome_map] using agree

def writeBack (f : CNF Nat) (p : Profile) : CNF Nat :=
  outsideRows f p.1.2.2 ++ summary p

theorem exact_writeBack_of_cache {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (cert : CacheValid (localRows f q.2,q) p) (a : Nat → Bool) :
    (writeBack f p).eval a = true ↔
    ∃ w : Nat → Bool,(∀ v ∉ q.2,w v = a v) ∧ f.eval w = true := by
  unfold writeBack
  rw [cert.1,summary_of_cache cert (layout_exact.mp valid).2.1]
  exact replace_exact size valid a

theorem replay_writeBack_of_cache {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (cert : CacheValid (localRows f q.2,q) p) {a : Names}
    (model : (writeBack f p).eval a.contains = true) :
    ∃ w, lift p a = some w ∧ f.eval w.contains = true ∧ ∀ v ∉ q.2,w.contains v = a.contains v := by
  unfold writeBack at model
  rw [cert.1,CNF.eval_append,Bool.and_eq_true] at model
  obtain ⟨w,done⟩ := Option.isSome_iff_exists.mp ((lift_ready_of_cache size valid cert a).mpr model.2)
  obtain ⟨localModel,agree⟩ := lift_of_cache size valid cert done
  refine ⟨w,done,(CNF.eval_eq_true_iff ..).mpr ?_,agree⟩
  intro r hr
  by_cases touch : TwoTerminal.touches q.2 r = true
  · exact (CNF.eval_eq_true_iff ..).mp localModel r (List.mem_filter.mpr ⟨hr,touch⟩)
  · have outside : r ∈ outsideRows f q.2 := List.mem_filter.mpr ⟨hr,by simp [touch]⟩
    have unchanged : (outsideRows f q.2).eval w.contains = (outsideRows f q.2).eval a.contains := by
      apply CNF.eval_congr
      intro v used
      obtain ⟨row,seen,b,lit⟩ := CNF.mem_vars.mp used
      exact agree v ((mem_outside.mp seen).2 (v,b) lit)
    exact (CNF.eval_eq_true_iff ..).mp (unchanged.trans model.1) r outside

theorem summary_reuses {k budget : Nat} {req : TableInput} {p : Profile}
    (hit : make k req = some p) (bound : req.2.2.length ≤ budget) :
    summary p = summary (inspect budget req) := summary_of_cache (make_valid hit) bound

theorem lift_large {k : Nat} {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (hit : make k (localRows f q.2,q) = some p) {a w : Names} (done : lift p a = some w) :
    (localRows f q.2).eval w.contains = true ∧ ∀ v ∉ q.2,w.contains v = a.contains v :=
  lift_of_cache size valid (make_valid hit) done

theorem lift_ready {k : Nat} {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (hit : make k (localRows f q.2,q) = some p) (a : Names) :
    (lift p a).isSome = true ↔ (summary p).eval a.contains = true :=
  lift_ready_of_cache size valid (make_valid hit) a

theorem exact_writeBack {k : Nat} {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (hit : make k (localRows f q.2,q) = some p) (a : Nat → Bool) :
    (writeBack f p).eval a = true ↔
    ∃ w : Nat → Bool,(∀ v ∉ q.2,w v = a v) ∧ f.eval w = true :=
  exact_writeBack_of_cache size valid (make_valid hit) a

theorem replay_writeBack {k : Nat} {f : CNF Nat} {q : Region} {p : Profile}
    (size : q.1.length ≤ 3) (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (hit : make k (localRows f q.2,q) = some p) {a : Names}
    (model : (writeBack f p).eval a.contains = true) :
    ∃ w, lift p a = some w ∧ f.eval w.contains = true ∧ ∀ v ∉ q.2,w.contains v = a.contains v :=
  replay_writeBack_of_cache size valid (make_valid hit) model

def regionQuery (k : Nat) (f : CNF Nat) (q : Region) : Option Profile :=
  if layout f.distinctVars.length f q.1 q.2 then make k (localRows f q.2,q) else none

def explore (k : Nat) (f : CNF Nat) : Option Profile :=
  (candidates f.distinctVars.length f).findSome? (regionQuery k f)

theorem explore_found {k : Nat} {f : CNF Nat} {p : Profile} (hit : explore k f = some p) :
    ∃ q ∈ candidates f.distinctVars.length f,
      layout f.distinctVars.length f q.1 q.2 = true ∧ make k (localRows f q.2,q) = some p := by
  obtain ⟨before,q,after,eq,done,_⟩ := List.findSome?_eq_some_iff.mp hit
  have offered : q ∈ candidates f.distinctVars.length f := by rw [eq]; simp
  by_cases valid : layout f.distinctVars.length f q.1 q.2 = true
  · exact ⟨q,offered,valid,by simpa [regionQuery,valid] using done⟩
  · simp [regionQuery,valid] at done

theorem explore_total_on_candidate {k : Nat} {f : CNF Nat} {q : Region}
    (offered : q ∈ candidates f.distinctVars.length f)
    (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (easy : ∀ g ∈ keys (localRows f q.2,q), binary g = true ∨ Renamable g ∨ g.distinctVars.length ≤ k) :
    (explore k f).isSome = true := by
  cases hit : explore k f with
  | none =>
    have failed : regionQuery k f q = none := List.findSome?_eq_none_iff.mp hit q offered
    have okay := make_total_for_keys easy (k := k)
    simp [regionQuery,valid] at failed
    simp [failed] at okay
  | some p => rfl

def reduce (k : Nat) (f : CNF Nat) : Option (CNF Nat × Profile) :=
  (explore k f).map (fun p => (writeBack f p,p))

theorem reduce_exact {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p)) :
    ∀ a : Nat → Bool,g.eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v ∉ p.1.2.2,w v = a v) ∧ f.eval w = true := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,stored⟩ := explore_found found
  have size := (candidates_shape offered).1
  intro a
  rw [make_input stored]
  exact exact_writeBack size valid stored a

theorem reduce_replays {k : Nat} {f g : CNF Nat} {p : Profile} {a : Names}
    (hit : reduce k f = some (g,p)) (model : g.eval a.contains = true) :
    ∃ w, lift p a = some w ∧ f.eval w.contains = true ∧
      ∀ v ∉ p.1.2.2,w.contains v = a.contains v := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,stored⟩ := explore_found found
  rw [make_input stored]
  exact replay_writeBack (candidates_shape offered).1 valid stored model


theorem write_back_strict_of_cache {f : CNF Nat} {q : Region} {p : Profile}
    (offered : q ∈ candidates f.distinctVars.length f)
    (valid : layout f.distinctVars.length f q.1 q.2 = true)
    (cert : CacheValid (localRows f q.2,q) p) :
    (writeBack f p).distinctVars.length < f.distinctVars.length := by
  obtain ⟨size,border,active⟩ := candidates_shape offered
  have same : writeBack f p = replace f.distinctVars.length f q := by
    unfold writeBack replace
    rw [cert.1,summary_of_cache cert (layout_exact.mp valid).2.1]
  rw [same]
  let g := replace f.distinctVars.length f q
  obtain ⟨v,inside⟩ := List.exists_mem_of_ne_nil q.2 (layout_exact.mp valid).1
  have sub : g.distinctVars.toFinset ⊆ f.distinctVars.toFinset :=
    fun _ h => List.mem_toFinset.mpr (replace_scope valid border _ (List.mem_toFinset.mp h)).1
  have absent : v ∉ g.distinctVars.toFinset := fun h =>
    (replace_scope valid border v (List.mem_toFinset.mp h)).2 inside
  have strict : g.distinctVars.toFinset ⊂ f.distinctVars.toFinset :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun eq => absent (eq.symm ▸ List.mem_toFinset.mpr (active inside))⟩
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] using Finset.card_lt_card strict

theorem reduce_strict {k : Nat} {f g : CNF Nat} {p : Profile} (hit : reduce k f = some (g,p)) :
    g.distinctVars.length < f.distinctVars.length := by
  obtain ⟨t,found,same⟩ := Option.map_eq_some_iff.mp hit
  cases same
  obtain ⟨q,offered,valid,stored⟩ := explore_found found
  exact write_back_strict_of_cache offered valid (make_valid stored)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large
