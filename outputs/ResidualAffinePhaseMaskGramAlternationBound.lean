import ResidualAffinePhaseMaskGramAlternation
import ResidualAffinePhaseMaskDenialRankVolume

/-! Each genuine refinement halves the current affine envelope. The complete
search thus takes a number of hull calls linear in the explicit vocabulary. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Board)
open Cofactor (Assignment)
open AffineClauseVolume (Covered worlds mem_worlds nonempty_worlds)

theorem hull_shape {ts : Table} {H : Equations} (hit : Support.hull ts = some H) :
    Board (Support.names ts) H ∧ H.length ≤ (Support.names ts).length := by
  let ns := Support.names ts
  obtain ⟨w,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  have loop (todo : List Nat) (G : Equations) (b : Board ns G) :
      Board ns (todo.foldl (fun old _ => Support.extendHull ((ts,ns),old)) G) ∧
        (todo.foldl (fun old _ => Support.extendHull ((ts,ns),old)) G).length ≤ G.length := by
    induction todo generalizing G with
    | nil => exact ⟨b,le_rfl⟩
    | cons _ todo ih =>
      have next := ih _ (Support.extendHull_board (p := ((ts,ns),G)) b)
      exact ⟨next.1,next.2.trans
        (Support.extendHull_length (p := ((ts,ns),G)) (fun _ h => h) b)⟩
  have done := loop ns (Support.seed (ns,w)) (Support.seed_board _)
  exact ⟨done.1,done.2.trans (Support.seed_length (ns,w)).le⟩

theorem masked_names (ts : Table) {P : Equations} {ns : List Nat}
    (original : Support.names ts ⊆ ns) (scope : Support.Local ns P) :
    Support.names (Support.masked (ts,P)) ⊆ ns := by
  intro v hv
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp hv
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp he
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
  have hit : t = multiply (u,(P,1)) := by simpa using ht
  change e ∈ t.1 at he
  rw [hit] at he
  change e ∈ u.1 ++ P at he
  exact (List.mem_append.mp he).elim
    (fun h => original (Support.names_scope (ts := ts) (t := u) hu e h hv))
    (fun h => scope e h hv)

theorem region_names (ts : Table) {P : Equations} {ns : List Nat} (flip : Bool)
    (original : Support.names ts ⊆ ns) (scope : Support.Local ns P) :
    Support.names (region ts P flip) ⊆ ns := by
  cases flip
  · exact masked_names ts original scope
  · intro v hv
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp hv
    have split : e ∈ P ∨ e ∈ (Support.masked (ts,P)).flatMap Prod.fst := by
      simpa [region,defect,negateTable,List.flatMap_map] using he
    exact split.elim (fun h => scope e h hv)
      (fun h => masked_names ts original scope (XORSAT.mem_labels.mpr ⟨e,h,hv⟩))

theorem next_local {ts : Table} {P H : Equations} {flip : Bool} {ns : List Nat}
    (original : Support.names ts ⊆ ns) (scope : Support.Local ns P)
    (hit : Support.hull (region ts P flip) = some H) : Support.Local ns H := by
  exact fun e he _ hv => region_names ts flip original scope ((hull_shape hit).1 e he |>.subset hv)

theorem local_covered {F : Equations} {ns : List Nat} (loc : Support.Local ns F) :
    Covered ns.toFinset F := by
  intro e he v hv
  simpa using loc e he hv

theorem proper_halves {s : Finset Nat} {P H : Equations}
    (old : Covered s P) (new : Covered s H) (sub : Nested P H) (strict : same H P ≠ true)
    (alive : XORSAT.Satisfiable H) :
    2 * (worlds s H).card ≤ (worlds s P).card := by
  have diff : AffineRelativeBasis.select P H ≠ [] := by
    intro empty
    apply strict
    apply (same_exact ..).mpr
    intro a
    refine ⟨sub a,fun on => (AffineRelativeBasis.select_exact P H a on).mp ?_⟩
    simp [empty,AffineSystem.Holds]
  have one : 1 ≤ (AffineRelativeBasis.select P H).length := List.length_pos_iff.mpr diff
  have equiv : worlds s (H ++ P) = worlds s H := by
    ext a
    rw [mem_worlds,mem_worlds,AffineRelativeBasis.holds_append,and_iff_left_iff_imp]
    exact sub _
  have live : XORSAT.Satisfiable (H ++ P) := by
    obtain ⟨a,on⟩ := alive
    exact ⟨a,(AffineRelativeBasis.holds_append ..).mpr ⟨on,sub a on⟩⟩
  have vol := DenialRank.rank_volume old new live
  rw [equiv] at vol
  rw [← vol]
  exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) one)

theorem volume_le (ns : List Nat) (P : Equations) :
    (worlds ns.toFinset P).card ≤ 2 ^ ns.length := by
  classical
  have count : Fintype.card (AffineClauseVolume.Bits ns.toFinset) = 2 ^ ns.toFinset.card := by
    simp
  calc
    _ ≤ Fintype.card (AffineClauseVolume.Bits ns.toFinset) := Finset.card_le_univ _
    _ = 2 ^ ns.toFinset.card := count
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (List.toFinset_card_le ns)

theorem collect_complete_volume {ts : Table} {ns : List Nat} {n : Nat} {P : Equations}
    {flip : Bool} {levels : List Equations} (input : BooleanTable ts)
    (original : Support.names ts ⊆ ns) (scope : Support.Local ns P)
    (volume : (worlds ns.toFinset P).card < 2 ^ n)
    (previous : Spans P (fun a => value a (region ts P (!flip)) ≠ 0))
    (rep : Represents ts P flip levels) :
    ∃ found, collect ts n P flip false = some found := by
  induction n generalizing P flip levels with
  | zero =>
    have no : Support.hull (region ts P flip) = none := by
      cases h : Support.hull (region ts P flip) with
      | none => rfl
      | some H =>
        exfalso
        have ⟨a,on⟩ := (Support.hull_exact h).2.2
        have pos := Finset.card_pos.mpr ((nonempty_worlds (local_covered scope)).mpr
          ⟨a,hull_inside h a on⟩)
        exact (Nat.not_lt_of_ge pos) (by simpa using volume)
    exact ⟨[],by simp [collect,no]⟩
  | succ n ih =>
    cases h : Support.hull (region ts P flip) with
    | none => exact ⟨[],by simp [collect,h]⟩
    | some H =>
      have strict : same H P ≠ true := fun eq => equal_stalls input previous h eq levels rep
      have inside := next_local original scope h
      have half := proper_halves (local_covered scope) (local_covered inside) (hull_inside h)
        strict (Support.hull_exact h).2.2
      have small : (worlds ns.toFinset H).card < 2 ^ n := by
        rw [pow_succ] at volume
        omega
      cases levels with
      | nil =>
        have zero := (Support.hull_none (region ts P flip)).mpr fun a => by
          by_cases on : P.Holds a
          · simpa [alternates] using (rep a on).symm
          · exact region_off ts flip on
        simp [zero] at h
      | cons F tail =>
        have span : Spans H (fun a => value a (region ts H (!(!flip))) ≠ 0) := by
          simpa using hull_spans_previous h
        obtain ⟨found,ok⟩ := ih inside small span (descend_representation input h rep)
        exact ⟨H::found,by simp [collect,h,strict,ok]⟩

def recover (ts : Table) : Option (List Equations) :=
  recognize ts ((Support.names ts).length + 2)

theorem recover_exact {ts : Table} {found : List Equations}
    (input : BooleanTable ts) (hit : recover ts = some found) :
    ∀ a, alternates found a ↔ value a ts ≠ 0 := recognizes input hit

theorem recover_complete {ts : Table} (input : BooleanTable ts) {levels : List Equations}
    (rep : ∀ a, alternates levels a ↔ value a ts ≠ 0) :
    ∃ found, recover ts = some found := by
  let ns := Support.names ts
  have scope : Support.Local ns ([] : Equations) := by simp [Support.Local]
  have before : Represents ts [] false levels := fun a on => by
    simpa [region_on ts false on] using rep a
  cases h : Support.hull (region ts [] false) with
  | none => exact ⟨[],by simp [recover,recognize,collect,h]⟩
  | some H =>
    have inside := next_local (ns := ns) (fun _ h => h) scope h
    have small : (worlds ns.toFinset H).card < 2 ^ (ns.length + 1) := by
      have le := volume_le ns H
      have pos : 0 < 2 ^ ns.length := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
    cases levels with
    | nil =>
      have zero : ∀ a, value a (region ts [] false) = 0 := by
        intro a
        simpa [alternates] using (before a (by simp [AffineSystem.Holds])).symm
      simp [(Support.hull_none _).mpr zero] at h
    | cons F tail =>
      have span : Spans H (fun a => value a (region ts H (!(!false))) ≠ 0) := by
        simpa using hull_spans_previous h
      obtain ⟨found,ok⟩ := collect_complete_volume input (fun _ h => h) inside small span
        (descend_representation input h before)
      refine ⟨H::found,?_⟩
      change collect ts ((ns.length + 1) + 1) [] false true = some (H::found)
      rw [collect,h]
      change Option.map (H :: ·) (collect ts (ns.length + 1) H (!false) false) = _
      rw [ok]
      rfl

theorem recover_iff (ts : Table) (input : BooleanTable ts) :
    (∃ found, recover ts = some found) ↔
      ∃ levels, ∀ a, alternates levels a ↔ value a ts ≠ 0 :=
  ⟨fun ⟨found,hit⟩ => ⟨found,recover_exact input hit⟩,fun ⟨_,rep⟩ => recover_complete input rep⟩

theorem recover_shortest {ts : Table} {found levels : List Equations}
    (input : BooleanTable ts) (hit : recover ts = some found)
    (rep : ∀ a, alternates levels a ↔ value a ts ≠ 0) : found.length ≤ levels.length := by
  obtain ⟨other,ok⟩ := finds input (le_refl levels.length) rep
  have equal := collect_hits_unique
    (show collect ts ((Support.names ts).length + 2) [] false true = some found from hit)
    (show collect ts levels.length [] false true = some other from ok)
  rw [equal]
  exact collect_length (show collect ts levels.length [] false true = some other from ok)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
