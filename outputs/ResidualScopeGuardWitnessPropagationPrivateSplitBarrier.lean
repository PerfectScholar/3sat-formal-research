import ResidualScopeGuardWitnessPropagationPrivateSplit
import ResidualScopeGuardWitnessPropagationPairDenialsEntry

/-! Every two-pin cell extends on each separate clause, even in an unsatisfiable global instance. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit

open Cslib.Logic.PL Cslib.Complexity
open PairDenials (Agrees blockers classify status)

set_option maxHeartbeats 900000

def DistinctThree (f : CNF Nat) : Prop := ∀ r ∈ f, r.length = 3 ∧ (r.map Prod.fst).Nodup

private theorem update_agrees {pins : Clause Nat} {a : Nat → Bool} (same : Agrees a pins)
    {v : Nat} (free : v ∉ pins.map Prod.fst) (s : Bool) : Agrees (Function.update a v s) pins := by
  intro l used
  have other : l.1 ≠ v := fun eq => free (eq ▸ List.mem_map_of_mem used)
  simpa [Function.update_of_ne other] using same l used

private theorem exists_agrees (pins : Clause Nat) (nd : (pins.map Prod.fst).Nodup) : ∃ a, Agrees a pins := by
  induction pins with
  | nil => exact ⟨fun _ => false,by simp [Agrees]⟩
  | cons l tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨a,same⟩ := ih rest
    refine ⟨Function.update a l.1 l.2,?_⟩
    intro q used
    rcases List.mem_cons.mp used with rfl | used
    · exact Function.update_self ..
    · exact update_agrees same fresh _ q used

theorem catalog_cell_consistent {b : Board} {t : PairDenials.Trial} (used : t ∈ PairDenials.catalog b) {c : PairDenials.Cell}
    (seen : c ∈ t) : (c.1.map Prod.fst).Nodup := by
  change t ∈ PairDenials.baseTrial b :: _ at used
  rcases List.mem_cons.mp used with rfl | rest
  · obtain rfl := List.mem_singleton.mp seen
    simp [PairDenials.cell]
  · rcases List.mem_append.mp rest with singles | pairs
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp singles
      simp only [PairDenials.singleTrial,List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl | rfl <;> simp [PairDenials.cell]
    · obtain ⟨x,_,chosen⟩ := List.mem_flatMap.mp pairs
      obtain ⟨y,ordered,rfl⟩ := List.mem_map.mp chosen
      have apart : x ≠ y := ne_of_lt (of_decide_eq_true (List.mem_filter.mp ordered).2)
      simp only [PairDenials.pairTrial,List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl | rfl | rfl | rfl <;> simp [PairDenials.cell,apart]

private theorem relabel_names (r : Clause Nat) :
    (r.relabel visible).map Prod.fst = (r.map Prod.fst).map visible := by
  simp only [Clause.relabel,List.map_map]
  rfl

private theorem relabel_distinct {r : Clause Nat} (h : (r.map Prod.fst).Nodup) :
    ((r.relabel visible).map Prod.fst).Nodup := by
  rw [relabel_names]
  exact h.map (by intro x y eq; unfold visible at eq; omega)

private theorem row_against_pins {r pins : Clause Nat} (size : r.length = 3)
    (nd : (r.map Prod.fst).Nodup) (small : pins.length ≤ 2) (consistent : (pins.map Prod.fst).Nodup) :
    ∃ a : Nat → Bool, Agrees a pins ∧ r.eval a = true := by
  have free : ∃ l ∈ r, l.1 ∉ pins.map Prod.fst := by
    by_contra! no
    have covered : r.map Prod.fst ⊆ pins.map Prod.fst := by
      intro v used
      obtain ⟨l,seen,rfl⟩ := List.mem_map.mp used
      exact no l seen
    have impossible := nd.length_le_of_subset covered
    simp only [List.length_map,size] at impossible
    omega
  obtain ⟨l,used,fresh⟩ := free
  obtain ⟨a,same⟩ := exists_agrees pins consistent
  refine ⟨Function.update a l.1 l.2,update_agrees same fresh _,(Clause.eval_eq_true_iff ..).mpr ?_⟩
  exact ⟨l,used,Function.update_self ..⟩

private theorem row_falsifiable {r : Clause Nat} (nd : (r.map Prod.fst).Nodup) :
    ∃ a : Nat → Bool, r.eval a = false := by
  have unchanged : (r.map Std.Sat.Literal.negate).map Prod.fst = r.map Prod.fst := by
    simp only [List.map_map]
    rfl
  obtain ⟨a,same⟩ := exists_agrees (r.map Std.Sat.Literal.negate) (unchanged ▸ nd)
  refine ⟨a,Bool.eq_false_iff.mpr ?_⟩
  intro model
  obtain ⟨l,used,sign⟩ := (Clause.eval_eq_true_iff ..).mp model
  have off := same l.negate (List.mem_map_of_mem used)
  obtain ⟨v,s⟩ := l
  cases s <;> simp [Std.Sat.Literal.negate,sign] at off

theorem every_pair_extends {f : CNF Nat} (shape : DistinctThree f) {r : Clause Nat} {i : Nat}
    (row : (r,i) ∈ f.zipIdx) {t : PairDenials.Trial} (used : t ∈ PairDenials.catalog (board f))
    {c : PairDenials.Cell} (seen : c ∈ t) : ∃ a : Nat → Bool, Agrees a c.1 ∧ status (board f) a (denial r i) = true := by
  have exactThree := shape r (List.fst_mem_of_mem_zipIdx row)
  obtain ⟨a,same,yes⟩ := row_against_pins (r := r.relabel visible) (by simpa using exactThree.1)
    (relabel_distinct exactThree.2) ((PairDenials.catalog_valid used).1 c seen).2 (catalog_cell_consistent used seen)
  exact ⟨a,same,(status_exact row a).trans yes⟩

theorem private_blockers_empty {f : CNF Nat} (shape : DistinctThree f) {r : Clause Nat} {i : Nat}
    (row : (r,i) ∈ f.zipIdx) {t : PairDenials.Trial} (used : t ∈ PairDenials.catalog (board f)) : blockers (denial r i) t = [] := by
  unfold blockers
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro c seen
    obtain ⟨a,same,yes⟩ := every_pair_extends shape row used seen
    have forms := ((PairDenials.catalog_valid used).1 c seen).1
    have wrong : classify (denial r i) c ≠ some false := by
      intro bad
      have no := PairDenials.classify_exact (board_good f) (r := denial r i) rfl forms same bad
      rw [yes] at no
      contradiction
    exact fun chose => wrong (beq_iff_eq.mp chose)

theorem consequences_empty {f : CNF Nat} (shape : DistinctThree f) :
    PairDenials.consequences (board f,PairDenials.catalog (board f)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c seen
  obtain ⟨d,used,h⟩ := List.mem_flatMap.mp seen
  obtain ⟨t,chosen,member⟩ := List.mem_flatMap.mp h
  obtain ⟨r,i,row,rfl⟩ := denials_mem.mp used
  simp [private_blockers_empty shape row chosen] at member

theorem no_complete_trial {f : CNF Nat} (shape : DistinctThree f) {r : Clause Nat} {i : Nat}
    (row : (r,i) ∈ f.zipIdx) {t : PairDenials.Trial} (used : t ∈ PairDenials.catalog (board f)) :
    PairDenials.complete (denial r i) t = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,no⟩ := row_falsifiable (relabel_distinct (shape r (List.fst_mem_of_mem_zipIdx row)).2)
  have empty := private_blockers_empty shape row used
  have all := (PairDenials.blockers_exact (r := denial r i) (board_good f) rfl (PairDenials.catalog_valid used) yes a).mp
    (by rw [empty]; rfl)
  simp [status_exact row a,no] at all

theorem project_declines {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ []) :
    PairDenials.project (board f) = none := by
  cases f with
  | nil => exact (nonempty rfl).elim
  | cons r tail =>
    let f : CNF Nat := r :: tail
    have row : (r,0) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr rfl
    have used : denial r 0 ∈ Signals.denials (board f) := denials_mem.mpr ⟨r,0,row,rfl⟩
    have no : PairDenials.findTrial (PairDenials.catalog (board f),denial r 0) = none := by
      apply List.find?_eq_none.mpr
      intro t chosen
      rw [no_complete_trial shape row chosen]
      decide
    have miss : PairDenials.summarize (PairDenials.catalog (board f),denial r 0) = none := by
      simp [PairDenials.summarize,no]
    have recorded : none ∈ PairDenials.summaries (board f,PairDenials.catalog (board f)) :=
      miss ▸ List.mem_map_of_mem used
    have fails : ¬ (PairDenials.summaries (board f,PairDenials.catalog (board f))).all Option.isSome = true := by
      intro complete
      exact Bool.false_ne_true (List.all_eq_true.mp complete none recorded)
    exact ite_eq_right fails

theorem run_declines {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ []) : PairDenials.run (encode f) = none := by
  have no : PairDenials.projectWith (board f,PairDenials.catalog (board f)) = none := project_declines shape nonempty
  simp [PairDenials.run,compile_encode,PairDenials.decideBoard,PairDenials.decideWith,no,consequences_empty shape,
    show TwoSAT.solve ([] : CNF Nat) = true by decide +kernel]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit
