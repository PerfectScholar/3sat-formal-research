import PolarityProjectionSearch
import CslibFrontier.Logics.Propositional.CNF

/-! Local polarity bounds carry no uniform SAT guarantee, even for width-one clauses. -/

namespace PolarityProjection

open Finset Cslib.Logic.PL

variable {I : Type} [DecidableEq I]

def clauseTree : Clause I → NNF I
  | [] => .const false
  | (v, p) :: tail => .or (.lit v p) (clauseTree tail)

def cnfTree : CNF I → NNF I
  | [] => .const true
  | c :: tail => .and (clauseTree c) (cnfTree tail)

omit [DecidableEq I] in
theorem clauseTree_eval (c : Clause I) (a : I → Bool) :
    (clauseTree c).eval a = c.eval a := by
  induction c with
  | nil => rfl
  | cons l tail ih => obtain ⟨v, p⟩ := l; simp [clauseTree, NNF.eval, ih]

omit [DecidableEq I] in
theorem cnfTree_eval (f : CNF I) (a : I → Bool) : (cnfTree f).eval a = f.eval a := by
  induction f with
  | nil => rfl
  | cons c tail ih => simp [cnfTree, NNF.eval, clauseTree_eval, ih]

omit [DecidableEq I] in
theorem cnfTree_satisfiable (f : CNF I) (env : I → Bool) :
    Extends (cnfTree f) ∅ env ↔ f.Satisfiable := by
  simp [Extends, Agree, CNF.Satisfiable, cnfTree_eval]

theorem solve_cnf_exact (f : CNF I) (env : I → Bool) :
    solve (cnfTree f) ∅ env = true ↔ f.Satisfiable :=
  (solve_exact _ _ _).trans (cnfTree_satisfiable f env)

omit [DecidableEq I] in
theorem clauseTree_nodes (c : Clause I) : (clauseTree c).nodeCount = 2 * c.length + 1 := by
  induction c with
  | nil => rfl
  | cons l tail ih =>
    obtain ⟨v, p⟩ := l
    simp only [clauseTree, NNF.nodeCount, ih, List.length_cons, Nat.mul_succ]
    omega

omit [DecidableEq I] in
theorem cnfTree_nodes (f : CNF I) :
    (cnfTree f).nodeCount = 2 * (f.vars.length + f.length) + 1 := by
  induction f with
  | nil => rfl
  | cons c tail ih =>
    simp only [cnfTree, NNF.nodeCount, clauseTree_nodes, ih, CNF.length_vars, List.map_cons,
      List.sum_cons, List.length_cons]
    omega

def localWidth : NNF I → Nat
  | .const _ | .lit _ _ => 0
  | .or l r => max (localWidth l) (localWidth r)
  | .and l r => max (clashes l r).card (max (localWidth l) (localWidth r))

theorem clauseTree_localWidth (c : Clause I) : localWidth (clauseTree c) = 0 := by
  induction c with
  | nil => rfl
  | cons l tail ih => obtain ⟨v, p⟩ := l; simp [clauseTree, localWidth, ih]

theorem clauseTree_scope_le (c : Clause I) : (clauseTree c).scope.card ≤ c.length := by
  induction c with
  | nil => simp [clauseTree, NNF.scope, NNF.atoms]
  | cons l tail ih =>
    obtain ⟨v, p⟩ := l
    have scope : (clauseTree ((v, p) :: tail)).scope = insert v (clauseTree tail).scope := by
      simp [clauseTree, NNF.scope, NNF.atoms]
    rw [scope, List.length_cons]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem cnfTree_localWidth_le (f : CNF I) (k : Nat) (width : ∀ c ∈ f, c.length ≤ k) :
    localWidth (cnfTree f) ≤ k := by
  induction f with
  | nil => exact Nat.zero_le _
  | cons c tail ih =>
    simp only [cnfTree, localWidth, max_le_iff, clauseTree_localWidth, Nat.zero_le, true_and]
    exact ⟨((card_le_card (clashes_subset_left _ _)).trans (clauseTree_scope_le c)).trans
      (width c List.mem_cons_self), ih fun d hd => width d (List.mem_cons_of_mem _ hd)⟩

theorem clauseTree_atoms {c : Clause I} {v : I} {p : Bool} :
    (v, p) ∈ (clauseTree c).atoms ↔ (v, p) ∈ c := by
  induction c with
  | nil => simp [clauseTree, NNF.atoms]
  | cons l tail ih =>
    obtain ⟨j, q⟩ := l
    simp only [clauseTree, NNF.atoms, mem_union, mem_singleton, List.mem_cons, ih]

theorem cnfTree_atoms {f : CNF I} {v : I} {p : Bool} :
    (v, p) ∈ (cnfTree f).atoms ↔ ∃ c ∈ f, (v, p) ∈ c := by
  induction f with
  | nil => simp [cnfTree, NNF.atoms]
  | cons c tail ih =>
    simp only [cnfTree, NNF.atoms, mem_union, clauseTree_atoms, ih, List.mem_cons]
    constructor
    · rintro (here | ⟨d, inTail, later⟩)
      · exact ⟨c, Or.inl rfl, here⟩
      · exact ⟨d, Or.inr inTail, later⟩
    · rintro ⟨d, rfl | inTail, occurrence⟩
      · exact Or.inl occurrence
      · exact Or.inr ⟨d, inTail, occurrence⟩

def units (polarity : Bool) (labels : List I) : CNF I :=
  labels.map fun v => [(v, polarity)]

omit [DecidableEq I] in
theorem units_mem {p : Bool} {labels : List I} {v : I} (inList : v ∈ labels) :
    [(v, p)] ∈ units p labels :=
  List.mem_map.mpr ⟨v, inList, rfl⟩

private theorem scope_suffix (f g : CNF I) : (cnfTree g).scope ⊆ (cnfTree (f ++ g)).scope := by
  intro v hv
  obtain ⟨⟨j, p⟩, hj, same⟩ := mem_image.mp hv
  change j = v at same
  subst j
  obtain ⟨c, hc, lit⟩ := cnfTree_atoms.mp hj
  exact mem_image.mpr ⟨(v, p), cnfTree_atoms.mpr ⟨c, List.mem_append.mpr (Or.inr hc), lit⟩, rfl⟩

private theorem width_ge_fixed (f : NNF I) (fixed : Finset I) :
    fixed.card ≤ liveWidth f fixed := by
  cases f with
  | const b => exact le_rfl
  | lit v p => exact le_rfl
  | or l r => exact le_max_left _ _
  | and l r => exact (card_le_card (subset_union_left (s₂ := clashes l r))).trans (le_max_left _ _)

theorem pending_from_units (labels : List I) (suffix : CNF I) (fixed : Finset I)
    (opposed : ∀ v ∈ labels, (v, false) ∈ (cnfTree suffix).atoms) :
    ((fixed ∩ (cnfTree suffix).scope) ∪ labels.toFinset).card ≤
      liveWidth (cnfTree (units true labels ++ suffix)) fixed := by
  induction labels generalizing fixed with
  | nil =>
    simpa only [units, List.map_nil, List.nil_append, List.toFinset_nil, union_empty] using
      (card_le_card (inter_subset_left (s₂ := (cnfTree suffix).scope))).trans
        (width_ge_fixed (cnfTree suffix) fixed)
  | cons v labels ih =>
    let l := clauseTree ([(v, true)] : Clause I)
    let r := cnfTree (units true labels ++ suffix)
    let next := relevant r (fixed ∪ clashes l r)
    have included : (cnfTree suffix).scope ⊆ r.scope := scope_suffix _ _
    have neg : (v, false) ∈ r.atoms := by
      obtain ⟨c, hc, hl⟩ := cnfTree_atoms.mp (opposed v List.mem_cons_self)
      exact cnfTree_atoms.mpr ⟨c, List.mem_append.mpr (Or.inr hc), hl⟩
    have crossed : v ∈ clashes l r :=
      mem_clashes.mpr ⟨true, clauseTree_atoms.mpr List.mem_cons_self, neg⟩
    have inSuffix : v ∈ (cnfTree suffix).scope :=
      mem_image.mpr ⟨(v, false), opposed v List.mem_cons_self, rfl⟩
    have carrying : (fixed ∩ (cnfTree suffix).scope) ∪ (v :: labels).toFinset ⊆
        (next ∩ (cnfTree suffix).scope) ∪ labels.toFinset := by
      intro q member
      rcases mem_union.mp member with external | used
      · obtain ⟨wasFixed, usedLater⟩ := mem_inter.mp external
        exact mem_union_left _ (mem_inter.mpr
          ⟨mem_inter.mpr ⟨mem_union_left _ wasFixed, included usedLater⟩, usedLater⟩)
      · rcases List.mem_cons.mp (List.mem_toFinset.mp used) with rfl | inTail
        · exact mem_union_left _ (mem_inter.mpr
            ⟨mem_inter.mpr ⟨mem_union_right _ crossed, included inSuffix⟩, inSuffix⟩)
        · exact mem_union_right _ (List.mem_toFinset.mpr inTail)
    have lower := ih next (fun q hq => opposed q (List.mem_cons_of_mem _ hq))
    have part : liveWidth r next ≤ liveWidth (cnfTree (units true (v :: labels) ++ suffix)) fixed := by
      change liveWidth r next ≤ max (fixed ∪ clashes l r).card
        (max (liveWidth l (relevant l (fixed ∪ clashes l r))) (liveWidth r next))
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact (card_le_card carrying).trans (lower.trans part)

theorem small_local_large_live (labels : List I) :
    let f := cnfTree (units true labels ++ units false labels)
    localWidth f ≤ 1 ∧ labels.toFinset.card ≤ liveWidth f ∅ := by
  dsimp only
  constructor
  · apply cnfTree_localWidth_le
    intro c hc
    rcases List.mem_append.mp hc with p | n
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp p
      simp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp n
      simp
  · have opposing : ∀ v ∈ labels, (v, false) ∈ (cnfTree (units false labels)).atoms :=
      fun v h => cnfTree_atoms.mpr ⟨[(v, false)], units_mem h, List.mem_cons_self⟩
    simpa only [empty_inter, empty_union] using pending_from_units labels (units false labels) ∅ opposing

theorem opposed_units_table_lower (labels : List I) :
    2 ^ labels.toFinset.card ≤ tableWork (cnfTree (units true labels ++ units false labels)) ∅ :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (small_local_large_live labels).2).trans (tableWork_lower _ _)

end PolarityProjection

#print axioms PolarityProjection.cnfTree_satisfiable
#print axioms PolarityProjection.solve_cnf_exact
#print axioms PolarityProjection.cnfTree_nodes
#print axioms PolarityProjection.cnfTree_localWidth_le
#print axioms PolarityProjection.small_local_large_live
#print axioms PolarityProjection.opposed_units_table_lower
