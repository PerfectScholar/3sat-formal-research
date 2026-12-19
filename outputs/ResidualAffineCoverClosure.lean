import ResidualAffineCoverEnvelopeSolve

/-! Recompute the rank of each still-live affine denial after every
linear restriction. The final board is the greatest stable subboard. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials strip strip_sublist strip_short)
open AffineCoverEnvelope (blockNeg blockNeg_sound blockNeg_complete)
open AffineRelativeBasis (holds_append Presents select select_cap_iff select_sublist)

set_option maxRecDepth 13500
set_option maxHeartbeats 7100000

abbrev Move := Equations × Equations

def Holds (q : Query) (a : Assignment) : Prop := q.1.Holds a ∧ ∀ d ∈ q.2,¬ d.Holds a

def Within (inner outer : Equations) : Prop := ∀ a : Assignment,inner.Holds a → outer.Holds a

def Stable (ds : Denials) (base : Equations) : Prop :=
  ∀ d ∈ ds,XORSAT.Satisfiable (d ++ base) → 1 < (select base d).length

def inspect (base d : Equations) : Option Equations :=
  if XORSAT.solve (d ++ base) then
    let rows := blockNeg base d
    if rows.isEmpty then none else some rows
  else some []

def offer (q : Query) (d : Equations) : Option Move := (inspect q.1 d).map (d,·)

def pick (q : Query) : Option Move := q.2.findSome? (offer q)

def advance (q : Query) : Query := (pick q).elim q fun p => (q.1 ++ p.2,strip q.2 p.1)

def close (q : Query) : Query := advance^[q.2.length] q

def available (q : Query) : Equations :=
  q.1 ++ (AffineCoverLeaf.bottom ++ (q.2.flatten.map AffineWidthTwo.negate))

private theorem block_visible (base d : Equations) :
    (blockNeg base d).isEmpty = true ↔ 1 < (select base d).length := by
  cases h : select base d with
  | nil => simp [blockNeg,h,AffineCoverLeaf.bottom]
  | cons r rest =>
    cases rest <;> simp [blockNeg,h]

theorem inspect_none_exact (base d : Equations) :
    inspect base d = none ↔ XORSAT.Satisfiable (d ++ base) ∧ 1 < (select base d).length := by
  simp only [inspect]
  by_cases live : XORSAT.solve (d ++ base) = true
  · rw [ite_eq_left live, (XORSAT.solve_eq_true_iff _).mp live |> eq_true,true_and,← block_visible]
    cases (blockNeg base d).isEmpty <;> simp
  · rw [ite_eq_right live]
    have dead : ¬ XORSAT.Satisfiable (d ++ base) := fun h => live ((XORSAT.solve_eq_true_iff _).mpr h)
    simp [dead]

theorem inspect_exact {base d appended : Equations} (hit : inspect base d = some appended)
    (a : Assignment) (on : base.Holds a) : appended.Holds a ↔ ¬ d.Holds a := by
  by_cases live : XORSAT.solve (d ++ base) = true
  · by_cases empty : (blockNeg base d).isEmpty = true
    · simp [inspect,live,empty] at hit
    · have eq : blockNeg base d = appended := by simpa [inspect,live,empty] using hit
      have thin : (select base d).length ≤ 1 := by
        have no : ¬ (1 < (select base d).length) := fun h => empty ((block_visible ..).mpr h)
        omega
      rw [← eq]
      exact ⟨blockNeg_complete on thin,blockNeg_sound on⟩
  · have nil : [] = appended := by simpa [inspect,live] using hit
    rw [← nil]
    exact ⟨fun _ model => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append ..).mpr ⟨model,on⟩⟩),
      fun _ => by simp [AffineSystem.Holds]⟩

theorem inspect_size {base d appended : Equations} (hit : inspect base d = some appended) :
    appended.length ≤ 1 ∧ ∀ e ∈ appended,e ∈ AffineCoverLeaf.bottom ∨ e ∈ d.map AffineWidthTwo.negate := by
  by_cases live : XORSAT.solve (d ++ base) = true
  · by_cases empty : (blockNeg base d).isEmpty = true
    · simp [inspect,live,empty] at hit
    · have eq : blockNeg base d = appended := by simpa [inspect,live,empty] using hit
      rw [← eq]
      cases choice : select base d with
      | nil => simp [blockNeg,choice,AffineCoverLeaf.bottom]
      | cons r more =>
        cases more with
        | nil =>
          have present : r ∈ select base d := by simp [choice]
          have src : r ∈ d := List.mem_reverse.mp ((select_sublist ..).subset present)
          exact ⟨by simp [blockNeg,choice],fun e he => Or.inr (by
            obtain rfl : e = AffineWidthTwo.negate r := by simpa [blockNeg,choice] using he
            exact List.mem_map_of_mem src)⟩
        | cons z tail => simp [blockNeg,choice]
  · have nil : [] = appended := by simpa [inspect,live] using hit
    simp [← nil]

theorem pick_spec {q : Query} {p : Move} (hit : pick q = some p) :
    p.1 ∈ q.2 ∧ inspect q.1 p.1 = some p.2 := by
  obtain ⟨d,used,answer⟩ := List.exists_of_findSome?_eq_some hit
  change offer q d = some p at answer
  obtain ⟨x,someRows,eq⟩ := Option.map_eq_some_iff.mp answer
  rcases eq with rfl
  exact ⟨used,someRows⟩

theorem no_pick (q : Query) :
    pick q = none ↔ ∀ d ∈ q.2,XORSAT.Satisfiable (d ++ q.1) ∧ 1 < (select q.1 d).length := by
  simp only [pick,List.findSome?_eq_none_iff,offer,Option.map_eq_none_iff,inspect_none_exact]

theorem advance_exact (q : Query) (a : Assignment) : Holds (advance q) a ↔ Holds q a := by
  cases hit : pick q with
  | none => simp [advance,hit]
  | some p =>
    obtain ⟨used,choice⟩ := pick_spec hit
    simp only [advance,hit,Option.elim_some,Holds,holds_append]
    constructor
    · rintro ⟨⟨on,added⟩,rem⟩
      refine ⟨on,?_⟩
      intro d hd
      by_cases same : d = p.1
      · subst d
        exact (inspect_exact choice _ on).mp added
      · exact rem d (List.mem_filter.mpr ⟨hd,by simp [same]⟩)
    · rintro ⟨on,all⟩
      exact ⟨⟨on,(inspect_exact choice a on).mpr (all _ used)⟩,fun d hd => all d (List.mem_filter.mp hd).1⟩

theorem advance_board (q : Query) : Within (advance q).1 q.1 := by
  intro a on
  cases hit : pick q with
  | none => simpa [advance,hit] using on
  | some p => exact ((holds_append ..).mp (by simpa [advance,hit] using on)).1

theorem advance_sublist (q : Query) : (advance q).2.Sublist q.2 := by
  cases hit : pick q with
  | none => simp [advance,hit]
  | some p => simpa [advance,hit] using strip_sublist q.2 p.1

theorem advance_scope {q : Query} (r : Eqn) (used : r ∈ (advance q).1) : r ∈ available q := by
  cases hit : pick q with
  | none => exact List.mem_append_left _ (by simpa [advance,hit] using used)
  | some p =>
    obtain ⟨present,look⟩ := pick_spec hit
    rcases List.mem_append.mp (show r ∈ q.1 ++ p.2 by simpa [advance,hit] using used) with old | added
    · exact List.mem_append_left _ old
    · have src := (inspect_size look).2 _ added
      apply List.mem_append_right
      rcases src with bottom | input
      · exact List.mem_append_left _ bottom
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp input
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,present,he⟩))

theorem round_invariants (q : Query) (n : Nat) :
    let st := (advance^[n]) q
    Within st.1 q.1 ∧ st.2.Sublist q.2 ∧ st.1.length ≤ q.1.length+n ∧ st.1 ⊆ available q := by
  induction n with
  | zero =>
    exact ⟨fun _ h => h,List.Sublist.refl _,by simp,fun _ used => List.mem_append_left _ used⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let st := (advance^[n]) q
    obtain ⟨fixed,pending,count,rows⟩ := ih
    refine ⟨fun a on => fixed a (advance_board st a on),(advance_sublist st).trans pending,?_,?_⟩
    · cases hit : pick st with
      | none =>
        have unchanged : advance st = st := by simp [advance,hit]
        change (advance st).1.length ≤ q.1.length+(n+1)
        rw [unchanged]
        exact count.trans (Nat.add_le_add_left (Nat.le_succ n) _)
      | some p =>
        have one := (inspect_size (pick_spec hit).2).1
        change (advance st).1.length ≤ q.1.length+(n+1)
        rw [advance,hit]
        simp only [Option.elim_some,List.length_append]
        simpa [Nat.add_assoc] using Nat.add_le_add count one
    · intro r hr
      have src := advance_scope r hr
      rcases List.mem_append.mp src with old | new
      · exact rows old
      · apply List.mem_append_right
        rcases List.mem_append.mp new with fixed | input
        · exact List.mem_append_left _ fixed
        · obtain ⟨e,he,rfl⟩ := List.mem_map.mp input
          obtain ⟨d,hd,he⟩ := List.mem_flatten.mp he
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨d,pending.subset hd,he⟩))

private theorem dropped_at_step {q : Query} {d : Equations} (source : d ∈ q.2)
    (gone : d ∉ (advance q).2) {a : Assignment} (on : (advance q).1.Holds a) : ¬ d.Holds a := by
  cases hit : pick q with
  | none => exact (gone (by simpa [advance,hit] using source)).elim
  | some p =>
    have equal : d = p.1 := by
      by_contra ne
      have stays : d ∈ strip q.2 p.1 := List.mem_filter.mpr ⟨source,by simp [ne]⟩
      have same : (advance q).2 = strip q.2 p.1 := by simp [advance,hit]
      exact gone (same.symm ▸ stays)
    obtain ⟨base,added⟩ := (holds_append ..).mp (show (q.1 ++ p.2).Holds a by simpa [advance,hit] using on)
    subst d
    exact (inspect_exact (pick_spec hit).2 a base).mp added

theorem rounds_removed (q : Query) (n : Nat) {d : Equations} (used : d ∈ q.2)
    (gone : d ∉ ((advance^[n]) q).2) {a : Assignment} (on : ((advance^[n]) q).1.Holds a) :
    ¬ d.Holds a := by
  induction n with
  | zero => exact (gone used).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at gone on
    let st := (advance^[n]) q
    by_cases pending : d ∈ st.2
    · exact dropped_at_step pending gone on
    · exact ih pending (advance_board st a on)

theorem close_exact (q : Query) (a : Assignment) : Holds (close q) a ↔ Holds q a := by
  have pass (n : Nat) : Holds ((advance^[n]) q) a ↔ Holds q a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact pass q.2.length

theorem close_stops (q : Query) : pick (close q) = none := by
  have stop (n : Nat) (st : Query) (cap : st.2.length ≤ n) : pick (advance^[n] st) = none := by
    induction n generalizing st with
    | zero =>
      change pick st = none
      cases hit : pick st with
      | none => rfl
      | some p => have := strip_short (pick_spec hit).1; omega
    | succ n ih =>
      cases hit : pick st with
      | none =>
        have fixed : advance st = st := by simp [advance,hit]
        rwa [Function.iterate_fixed fixed]
      | some p =>
        have shrinks : (advance st).2.length < st.2.length := by simpa [advance,hit] using strip_short (pick_spec hit).1
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stop _ _ le_rfl

end CanonicalResidual.PhaseJoin.AffineCoverClosure

