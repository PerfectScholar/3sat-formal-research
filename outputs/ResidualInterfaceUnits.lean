import ResidualInterfaceSplit
import PropagationRepair
import Mathlib.Combinatorics.Colex
import Mathlib.Order.Prod.Lex.Basic

/-! Extend an offered phase with its certified local unit consequences. -/
namespace CanonicalResidual.InterfaceUnits

open Finset Cslib.Logic.PL ForwardKnowledge PropagationRepair Phase

abbrev OrderedLiteral := Lex (Literal Nat)

private def index (r : Row) : Colex (Finset OrderedLiteral) := toColex (r.map toLex.toEmbedding)

private def indexEmbedding : Row ↪ Colex (Finset OrderedLiteral) :=
  ⟨index,fun _ _ eq => Finset.map_inj.mp (toColex.injective eq)⟩

private def readRow (r : Colex (Finset OrderedLiteral)) : Clause Nat :=
  ((ofColex r).sort (· ≤ ·)).map ofLex

def ordered (r : Row) : Clause Nat := readRow (index r)

theorem ordered_mem {r : Row} {l : Literal Nat} : l ∈ ordered r ↔ l ∈ r := by
  simp only [ordered,readRow,index,ofColex_toColex,List.mem_map,Finset.mem_sort]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have placed : toLex (ofLex v) ∈ r.map toLex.toEmbedding := by rw [toLex_ofLex]; exact hv
    exact (Finset.mem_map' toLex.toEmbedding).mp placed
  · intro used
    exact ⟨toLex l,(Finset.mem_map' toLex.toEmbedding).mpr used,rfl⟩

def rows (f : Key) : CNF Nat := ((f.map indexEmbedding).sort (· ≤ ·)).map readRow

theorem rows_member {f : Key} {r : Clause Nat} (known : r ∈ rows f) :
    ∃ c ∈ f, ordered c = r := by
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp known
  obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp ((Finset.mem_sort _).mp hc)
  exact ⟨r,hr,eq⟩

theorem ordered_length (r : Row) : (ordered r).length = r.card := by
  simp [ordered,readRow,index]

def program (f : Key) : List (Rule (Literal Nat)) := compile (rows f)

def extend (f : Key) (p : Row) : Row := close (program f) p

theorem unit_rule {f : Key} {r : Row} {l : Literal Nat} (known : r ∈ f) (used : l ∈ r) :
    rule (ordered r) l ∈ program f := original_rule _ _ _
      (List.mem_map.mpr ⟨index r,(Finset.mem_sort _).mpr (Finset.mem_map.mpr ⟨r,known,rfl⟩),rfl⟩) (ordered_mem.mpr used)

theorem body_iff (r : Row) (l : Literal Nat) (p : Row) : (rule (ordered r) l).body ⊆ p ↔
    ∀ w ∈ r, w ≠ l → opposite w ∈ p := by
  constructor
  · intro all w used neq
    exact all (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_filter.mpr
      ⟨ordered_mem.mpr used,bne_iff_ne.mpr neq⟩,rfl⟩))
  · intro all w used
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
    obtain ⟨hv,neq⟩ := List.mem_filter.mp hv
    exact all v (ordered_mem.mp hv) (bne_iff_ne.mp neq)

theorem extend_sound {f : Key} {p : Row} {a : Nat → Bool} (model : Holds a f)
    (marks : ∀ l ∈ p, a l.1 = l.2) : ∀ l ∈ extend f p, a l.1 = l.2 := by
  have raw : (rows f).eval a = true := by
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro r known
    obtain ⟨c,hc,rfl⟩ := rows_member known
    obtain ⟨l,lit,hit⟩ := model c hc
    exact List.any_eq_true.mpr ⟨l,ordered_mem.mpr lit,(Literal.eval_eq_true_iff _ _).mpr hit⟩
  exact close_sound _ _ (compile_sound _ _ raw) p marks

theorem extend_vars {f : Key} {p : Row} (seed : Obligation.names p ⊆ vars f) :
    Obligation.names (extend f p) ⊆ vars f := by
  have known (r : Rule (Literal Nat)) (present : r ∈ program f) : r.head.1 ∈ vars f := by
    obtain ⟨c,hc,listed⟩ := List.mem_flatMap.mp present
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp listed
    obtain ⟨row,seen,rfl⟩ := rows_member hc
    exact mem_vars.mpr ⟨row,seen,l.2,ordered_mem.mp hl⟩
  let active := (vars f).biUnion fun v => ({(v,true),(v,false)} : Row)
  have active_iff (l : Literal Nat) : l ∈ active ↔ l.1 ∈ vars f := by
    rcases l with ⟨v,s⟩
    cases s <;> simp [active]
  have closed : Closed (program f) active := by
    apply Finset.Subset.antisymm _ (seed_step _ _)
    intro l hl
    rcases mem_step.mp hl with same | ⟨r,hr,_,rfl⟩
    · exact same
    · exact (active_iff _).mpr (known r hr)
  have sub : extend f p ⊆ active := close_least _ closed fun l hl =>
    (active_iff _).mpr (seed (Obligation.mem_names.mpr ⟨l.2,hl⟩))
  intro v used
  obtain ⟨s,hs⟩ := Obligation.mem_names.mp used
  exact (active_iff _).mp (sub hs)

theorem close_contains (f : Key) (p : Row) : p ⊆ extend f p := ForwardKnowledge.close_contains _ _

theorem derive {f : Key} {p r : Row} {l : Literal Nat} (row : r ∈ f) (lit : l ∈ r)
    (falsified : ∀ w ∈ r, w ≠ l → opposite w ∈ extend f p) : l ∈ extend f p := by
  have fixed : Closed (program f) (extend f p) := close_closed _ _
  exact derives_of_closed fixed (unit_rule row lit) ((body_iff r l _).mpr falsified)

theorem closed_of_no_units {f : Key} {q : Row} (consistent : ¬ Tautological q)
    (wide : ∀ r ∈ restrictPlan f q, 1 < r.card) : Closed (program f) q := by
  apply Finset.Subset.antisymm _ (seed_step _ _)
  intro l known
  rcases mem_step.mp known with old | ⟨r,present,body,rfl⟩
  · exact old
  obtain ⟨raw,fromF,inRaw⟩ := List.mem_flatMap.mp present
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inRaw
  obtain ⟨row,seen,rfl⟩ := rows_member fromF
  change l ∈ q
  by_contra absent
  have derived := (body_iff row l q).mp body
  have disj : Disjoint row q := Finset.disjoint_left.mpr fun w old placed => by
    by_cases same : w = l
    · exact absent (same ▸ placed)
    · exact consistent ⟨w,placed,derived w old same⟩
  let short := row.filter fun w => w.1 ∉ Obligation.names q
  have shortSeen : short ∈ restrictPlan f q := mem_restrictPlan.mpr ⟨row,seen,disj,rfl⟩
  have atMost : short ⊆ {l} := by
    intro w used
    obtain ⟨old,unset⟩ := Finset.mem_filter.mp used
    apply Finset.mem_singleton.mpr
    by_contra diff
    exact unset (Obligation.mem_names.mpr ⟨!w.2,derived w old diff⟩)
  exact (not_le_of_gt (wide short shortSeen)) ((Finset.card_le_card atMost).trans (by simp))

theorem rule_count (f : Key) : (program f).length = ((rows f).map List.length).sum := compile_length _

theorem rule_count_width (f : Key) (m : Nat) (width : ∀ r ∈ f, r.card ≤ m) :
    (program f).length ≤ f.card*m := by
  rw [rule_count]
  have len (c : Clause Nat) (included : c ∈ rows f) : c.length ≤ m := by
    obtain ⟨r,hr,rfl⟩ := rows_member included
    simpa [ordered,readRow,index] using width r hr
  have bound := List.sum_le_length_nsmul ((rows f).map List.length) m (by
    intro n found
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp found
    exact len c hc)
  simpa only [rows,List.length_map,Finset.length_sort,Finset.card_map,nsmul_eq_mul,Nat.cast_id] using bound

theorem sweep_budget (f : Key) (p : Row) :
    sweeps (program f) ((heads (program f) \ p).card) p ≤ (program f).length :=
  close_sweeps_le_rules _ _

theorem examinations_width (f : Key) (p : Row) (m : Nat) (width : ∀ r ∈ f, r.card ≤ m) :
    sweeps (program f) ((heads (program f) \ p).card) p * (program f).length ≤ (f.card*m)^2 := by
  rw [pow_two]
  have len := rule_count_width f m width
  exact Nat.mul_le_mul ((sweep_budget f p).trans len) len

end CanonicalResidual.InterfaceUnits

#print axioms CanonicalResidual.InterfaceUnits.extend_sound
#print axioms CanonicalResidual.InterfaceUnits.closed_of_no_units
#print axioms CanonicalResidual.InterfaceUnits.sweep_budget
#print axioms CanonicalResidual.InterfaceUnits.examinations_width
