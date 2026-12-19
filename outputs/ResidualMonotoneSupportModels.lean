import ResidualMonotoneSupportSynthesis

namespace CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis

open Cslib.Logic.PL
open MonotoneSynthesis (sides positions phases combinations)

def Table.pins (offer : Nat → Nat → Bool) : Prop :=
  offer 0 0 = true ∧ offer 6 0 = true ∧ offer 1 0 = true

def Table.excludesHalf (k : Nat) (offer : Nat → Nat → Bool) : Prop :=
  ∀ v ∈ (List.range 4).map (· + 2), ∀ q ∈ phases k, q.testBit 0 = false → offer v q = false

structure Table (k : Nat) (offer : Nat → Nat → Bool) (take : Bool → Pattern → Bool)
    (support : Bool → Pattern → Nat → Bool) : Prop where
  cover : ∀ v ∈ positions false, ∀ w ∈ positions true,
    ∃ q ∈ phases k, offer v q = true ∧ offer w q = true
  pinned : Table.pins offer
  half : Table.excludesHalf k offer
  cap : ∀ s q, q ∈ phases k → ∀ p ∈ combinations 3 (positions s), ∃ v ∈ p, offer v q = false
  link : ∀ s g, g ∈ guards k → ∀ v ∈ positions s, ∀ q ∈ phases k,
    activeAt g q = true → offer v q = true → support s g v = true
  guardCap : ∀ s g, g ∈ guards k → take s g = true → ∀ p ∈ combinations (4 - g.length) (positions s),
    ∃ v ∈ p, support s g v = false
  cut : ∀ s q, q ∈ phases k → ∃ g ∈ guards k, activeAt g q = true ∧ take s g = true
  opposite : ∀ s x, x ∈ List.range k → take s [(x, false)] = false ∨ take s [(x, true)] = false

def assignment (offer : Nat → Nat → Bool) (take : Bool → Pattern → Bool)
    (support : Bool → Pattern → Nat → Bool) : Atom → Bool
  | .offer v q => offer v q
  | .witness v w q => offer v q && offer w q
  | .choose s g => take s g
  | .present s g v => support s g v

private theorem side_mem (s : Bool) : s ∈ sides := by cases s <;> decide

theorem sat_of_table {k} {offer take support} (table : Table k offer take support) : (formula k).Satisfiable := by
  refine ⟨assignment offer take support, (CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r inFormula
  simp only [formula, List.mem_append] at inFormula
  rcases inFormula with (((covers | pins) | caps) | blocks)
  · obtain ⟨v, inV, one⟩ := List.mem_flatMap.mp covers
    obtain ⟨w, inW, both⟩ := List.mem_flatMap.mp one
    rcases List.mem_append.mp both with localRows | disjunction
    · obtain ⟨q, _, within⟩ := List.mem_flatMap.mp localRows
      simp only [List.mem_cons, List.not_mem_nil, or_false] at within
      rcases within with rfl | rfl <;>
        cases hv : offer v q <;> cases hw : offer w q <;>
        simp [assignment, Clause.eval_cons, Literal.eval, hv, hw]
    · obtain rfl := List.mem_singleton.mp disjunction
      obtain ⟨q, range, yesL, yesR⟩ := table.cover v inV w inW
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨(.witness v w q, true), List.mem_map_of_mem range, by simp [assignment, yesL, yesR]⟩
  · rcases List.mem_append.mp pins with atOrigin | onHalf
    · obtain ⟨p0, p6, p1⟩ := table.pinned
      simp only [List.mem_cons, List.not_mem_nil, or_false] at atOrigin
      rcases atOrigin with rfl | rfl | rfl <;> simp [assignment, Clause.eval_cons, Literal.eval, p0, p6, p1]
    · obtain ⟨v, member, onV⟩ := List.mem_flatMap.mp onHalf
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp onV
      obtain ⟨range, bit⟩ := List.mem_filter.mp hq
      have off := table.half v member q range (by simpa using bit)
      simp [assignment, Clause.eval_cons, Literal.eval, off]
  · obtain ⟨s, _, localRows⟩ := List.mem_flatMap.mp caps
    obtain ⟨q, range, onQ⟩ := List.mem_flatMap.mp localRows
    obtain ⟨p, combo, rfl⟩ := List.mem_map.mp onQ
    obtain ⟨v, member, off⟩ := table.cap s q range p combo
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(.offer v q, false), List.mem_map_of_mem member, off⟩
  · obtain ⟨s, _, localRows⟩ := List.mem_flatMap.mp blocks
    simp only [sideClauses, List.mem_append] at localRows
    rcases localRows with ((byGuard | cuts) | opposites)
    · obtain ⟨g, listed, onG⟩ := List.mem_flatMap.mp byGuard
      rcases List.mem_append.mp onG with links | bounds
      · obtain ⟨v, inV, onV⟩ := List.mem_flatMap.mp links
        obtain ⟨q, onQ, rfl⟩ := List.mem_map.mp onV
        obtain ⟨range, active⟩ := List.mem_filter.mp onQ
        by_cases yes : offer v q = true
        · have present := table.link s g listed v inV q range active yes
          simp [assignment, Clause.eval_cons, Literal.eval, present]
        · simp [assignment, Clause.eval_cons, Literal.eval, Bool.eq_false_iff.mpr yes]
      · obtain ⟨p, combo, rfl⟩ := List.mem_map.mp bounds
        by_cases chosen : take s g = true
        · obtain ⟨v, member, off⟩ := table.guardCap s g listed chosen p combo
          exact (Clause.eval_eq_true_iff ..).mpr ⟨(.present s g v, false),
            List.mem_cons_of_mem _ (List.mem_map_of_mem member), off⟩
        · simp [assignment, Clause.eval_cons, Literal.eval, Bool.eq_false_iff.mpr chosen]
    · obtain ⟨q, range, rfl⟩ := List.mem_map.mp cuts
      obtain ⟨g, listed, active, chosen⟩ := table.cut s q range
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(.choose s g, true),
        List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, active⟩), chosen⟩
    · obtain ⟨x, inX, rfl⟩ := List.mem_map.mp opposites
      rcases table.opposite s x inX with off | off <;> simp [assignment, Clause.eval_cons, Literal.eval, off]

theorem table_of_assignment {k} {a : Atom → Bool} (m : (formula k).eval a = true) :
    Table k (fun v q => a (.offer v q)) (fun s g => a (.choose s g)) (fun s g v => a (.present s g v)) := by
  let offer v q := a (.offer v q)
  let take s g := a (.choose s g)
  let support s g v := a (.present s g v)
  have holds := (CNF.eval_eq_true_iff ..).mp m
  have coverRow {r} (mem : r ∈ coverClauses k) : Clause.eval a r = true :=
    holds r (by simp only [formula, List.mem_append]; exact Or.inl (Or.inl (Or.inl mem)))
  have pinRow {r} (mem : r ∈ pinnedClauses k) : Clause.eval a r = true :=
    holds r (by simp only [formula, List.mem_append]; exact Or.inl (Or.inl (Or.inr mem)))
  have capRow {r} (mem : r ∈ capClauses k) : Clause.eval a r = true :=
    holds r (by simp only [formula, List.mem_append]; exact Or.inl (Or.inr mem))
  have sideRow {r s} (mem : r ∈ sideClauses k s) : Clause.eval a r = true :=
    holds r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, side_mem s, mem⟩))
  have guardRow {r s g} (mem : r ∈ guardClauses k s g) (listed : g ∈ guards k) : Clause.eval a r = true :=
    sideRow (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, listed, mem⟩)))
  change Table k offer take support
  constructor
  · intro v inV w inW
    have member {r} (there : r ∈ ((phases k).flatMap fun q =>
        [[(.witness v w q, false), (.offer v q, true)], [(.witness v w q, false), (.offer w q, true)]]) ++
        [(phases k).map fun q => (.witness v w q, true)]) : r ∈ coverClauses k :=
      List.mem_flatMap.mpr ⟨v, inV, List.mem_flatMap.mpr ⟨w, inW, there⟩⟩
    have cell := coverRow (member (List.mem_append_right _ (List.mem_singleton_self _)))
    obtain ⟨l, seen, on⟩ := (Clause.eval_eq_true_iff ..).mp cell
    obtain ⟨q, range, rfl⟩ := List.mem_map.mp seen
    have yesL := coverRow (member (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, range, List.mem_cons_self ..⟩)))
    have yesR := coverRow (r := [(.witness v w q, false), (.offer w q, true)])
      (member (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, range, by simp⟩)))
    exact ⟨q, range, by simpa [offer, Clause.eval_cons, Literal.eval, on] using yesL,
      by simpa [offer, Clause.eval_cons, Literal.eval, on] using yesR⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [offer, Clause.eval_cons, Literal.eval] using pinRow (r := [(.offer 0 0, true)]) (by simp [pinnedClauses])
    · simpa [offer, Clause.eval_cons, Literal.eval] using pinRow (r := [(.offer 6 0, true)]) (by simp [pinnedClauses])
    · simpa [offer, Clause.eval_cons, Literal.eval] using pinRow (r := [(.offer 1 0, true)]) (by simp [pinnedClauses])
  · intro v hv q hq bit
    have h : [(.offer v q, false)] ∈ pinnedClauses k := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem (List.mem_filter.mpr ⟨hq, by simp [bit]⟩)⟩)
    simpa [offer, Clause.eval_cons, Literal.eval] using pinRow h
  · intro s q range p combo
    have yes := capRow (List.mem_flatMap.mpr ⟨s, side_mem s,
      List.mem_flatMap.mpr ⟨q, range, List.mem_map_of_mem combo⟩⟩)
    obtain ⟨l, seen, on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp seen
    exact ⟨v, hv, on⟩
  · intro s g listed v hv q range active on
    have h : [(.offer v q, false), (.present s g v, true)] ∈ guardClauses k s g :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv,
        List.mem_map_of_mem (List.mem_filter.mpr ⟨range, active⟩)⟩)
    simpa [support, Clause.eval_cons, Literal.eval, show a (.offer v q) = true from on] using guardRow h listed
  · intro s g listed on p combo
    have yes := guardRow (List.mem_append_right _ (List.mem_map_of_mem combo)) listed
    obtain ⟨l, seen, works⟩ := (Clause.eval_eq_true_iff ..).mp yes
    rcases List.mem_cons.mp seen with rfl | inRest
    · cases (show true = false from on.symm.trans works)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp inRest
      exact ⟨v, hv, works⟩
  · intro s q range
    have h : _ ∈ sideClauses k s := List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem range))
    obtain ⟨l, seen, on⟩ := (Clause.eval_eq_true_iff ..).mp (sideRow h)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp seen
    obtain ⟨listed, active⟩ := List.mem_filter.mp hg
    exact ⟨g, listed, active, on⟩
  · intro s x hx
    have yes := sideRow (s := s) (List.mem_append_right _ (List.mem_map_of_mem hx))
    simpa [take, Clause.eval_cons, Literal.eval] using yes

theorem table_of_sat {k} (yes : (formula k).Satisfiable) : ∃ offer take support, Table k offer take support := by
  obtain ⟨a, model⟩ := yes
  exact ⟨_, _, _, table_of_assignment model⟩

theorem formula_iff_table (k : Nat) : (formula k).Satisfiable ↔ ∃ offer take support, Table k offer take support :=
  ⟨table_of_sat, fun ⟨_, _, _, valid⟩ => sat_of_table valid⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.SupportSynthesis
