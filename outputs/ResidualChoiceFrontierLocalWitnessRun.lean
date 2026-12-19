import ResidualChoiceFrontierLocalWitness

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness

open SemanticScope (bucket outside mem_outside)
open ConsequenceClosure (shortWords mem_shortWords)

/-- A polynomial-size envelope for fixed carry. It is used in the tape bound only. -/
def tablePool (carry : Nat) (alphabet : List Nat) : Network :=
  let ws := shortWords palette carry
  let rowLists := shortWords ws ws.length
  (shortWords alphabet carry).flatMap fun ns => rowLists.map fun rs => (ns,rs)

theorem emitted_pool {carry v : Nat} {ts : Network} {t : Table} {alphabet : List Nat}
    (namesIn : names ts ⊆ alphabet) (ready : ∀ q ∈ triples (bucket ts v),(visible v q).length ≤ carry)
    (seen : t ∈ emitted carry v ts) : t ∈ tablePool carry alphabet := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
  have header : visible v q ⊆ alphabet := fun _ h => namesIn (names_from_triple hq (mem_visible.mp h).1)
  have samplesBound : (samples carry (visible v q)).length ≤ (shortWords palette carry).length :=
    List.length_filter_le ..
  have rowCount : (localTable carry v q).2.length ≤ (shortWords palette carry).length :=
    (List.length_filter_le ..).trans samplesBound
  have words : (localTable carry v q).2 ⊆ shortWords palette carry := fun _ h =>
    (List.mem_filter.mp (List.mem_filter.mp h).1).1
  exact List.mem_flatMap.mpr ⟨visible v q,mem_shortWords.mpr ⟨ready q hq,header⟩,
    List.mem_map.mpr ⟨(localTable carry v q).2,mem_shortWords.mpr ⟨rowCount,words⟩,rfl⟩⟩

def select (carry : Nat) (ts : Network) : Option Network := (names ts).findSome? (tryAt carry ts)

def advance (carry : Nat) (ts : Network) : Network := (select carry ts).getD ts

theorem advance_exact (carry : Nat) (ts : Network) : Sat (advance carry ts) ↔ Sat ts := by
  cases found : select carry ts with
  | none => simp [advance,found]
  | some result =>
    obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some found
    simpa [advance,found] using tryAt_exact h

theorem advance_names (carry : Nat) (ts : Network) :
    names (advance carry ts) ⊆ names ts ∧
      (select carry ts = none ∨ (names (advance carry ts)).length < (names ts).length) := by
  cases found : select carry ts with
  | none => simp [advance,found]
  | some result =>
    obtain ⟨_,_,h⟩ := List.exists_of_findSome?_eq_some found
    have next := tryAt_names h
    simpa [advance,found] using And.intro next.1 next.2.2

def PoolInvariant (carry : Nat) (source state : Network) : Prop :=
  state.Nodup ∧ state ⊆ source ++ tablePool carry (names source) ∧ names state ⊆ names source

theorem initial_pool (carry : Nat) (ts : Network) : PoolInvariant carry ts ts.dedup := by
  refine ⟨List.nodup_dedup _,fun _ used => List.mem_append_left _ (List.mem_dedup.mp used),?_⟩
  intro u hu
  obtain ⟨t,seen,h⟩ := mem_names.mp hu
  exact mem_names.mpr ⟨t,List.mem_dedup.mp seen,h⟩

theorem advance_pool {carry : Nat} {source state : Network} (inv : PoolInvariant carry source state) :
    PoolInvariant carry source (advance carry state) := by
  cases found : select carry state with
  | none => simpa [advance,found] using inv
  | some out =>
    obtain ⟨v,_,hit⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨_,fits,shape⟩ := tryAt_info hit
    have next : advance carry state = (emitted carry v state ++ outside state v).dedup := by
      rw [advance,found,Option.getD_some,shape]
    refine ⟨by rw [next]; exact List.nodup_dedup _,?_ ,fun _ h => inv.2.2 ((advance_names carry state).1 h)⟩
    intro t used
    rw [next] at used
    rcases List.mem_append.mp (List.mem_dedup.mp used) with fresh | old
    · exact List.mem_append_right _ (emitted_pool inv.2.2 fits fresh)
    · exact inv.2.1 (mem_outside.mp old).1

def close (carry : Nat) (ts : Network) : Network := (advance carry)^[(names ts).length] ts.dedup

theorem close_exact (carry : Nat) (ts : Network) : Sat (close carry ts) ↔ Sat ts := by
  have steps (k : Nat) : Sat ((advance carry)^[k] ts.dedup) ↔ Sat ts := by
    induction k with
    | zero =>
      change Sat ts.dedup ↔ Sat ts
      unfold Sat Holds
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_exact ..).trans ih
  exact steps _

theorem close_stops (carry : Nat) (ts : Network) : select carry (close carry ts) = none := by
  have length : (names ts.dedup).length ≤ (names ts).length :=
    (List.nodup_dedup _).length_le_of_subset (initial_pool carry ts).2.2
  have settles (k : Nat) (current : Network) (fit : (names current).length ≤ k) :
      select carry ((advance carry)^[k] current) = none := by
    induction k generalizing current with
    | zero =>
      have empty : names current = [] := List.length_eq_zero_iff.mp (by omega)
      simp [select,empty]
    | succ k ih =>
      rcases (advance_names carry current).2 with stuck | decreases
      · have fixed : advance carry current = current := by simp [advance,stuck]
        rw [Function.iterate_fixed fixed,stuck]
      · rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact settles _ _ length

def decideLocal (carry : Nat) (ts : Network) : Option Bool :=
  RowProjection.decideFactor (carry+1) carry (close carry ts)

theorem decideLocal_exact {carry : Nat} {ts : Network} {b : Bool} (hit : decideLocal carry ts = some b) :
    b = true ↔ Sat ts := (RowProjection.decideFactor_exact hit).trans (close_exact carry ts)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness
