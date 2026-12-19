import ResidualJointPivotResources
import ResidualJointPivotImplication

/-! Keep logically weakest phases, preferring shorter and earlier equivalent representatives. -/
namespace CanonicalResidual.SemanticJointPivot

open Cslib.Logic.PL
open PairProjection (Input localRows outsideRows)
open JointPivot (pool slot emit implies)

abbrev Tagged := CNF Nat × Nat

abbrev Binary (f : CNF Nat) : Prop := ∀ r ∈ f, r.length ≤ 2

abbrev Entails (f g : CNF Nat) : Prop := ∀ a, f.eval a = true → g.eval a = true

def earlier (weak strong : Tagged) : Bool :=
  decide (weak.1.length < strong.1.length) ||
    (weak.1.length == strong.1.length && decide (weak.2 < strong.2))

def removedBy (strong weak : Tagged) : Bool :=
  implies (strong.1,weak.1) && (!implies (weak.1,strong.1) || earlier weak strong)

theorem earlier_iff (f g : Tagged) : earlier f g = true ↔
    f.1.length < g.1.length ∨ (f.1.length = g.1.length ∧ f.2 < g.2) := by
  simp [earlier,Bool.or_eq_true,Bool.and_eq_true]

private theorem earlier_trans {f g h : Tagged} (fg : earlier f g = true) (gh : earlier g h = true) :
    earlier f h = true := by
  rw [earlier_iff] at fg gh ⊢
  rcases fg with less | ⟨same,smaller⟩ <;> rcases gh with lt | ⟨equal,low⟩
  · exact .inl (less.trans lt)
  · exact .inl (less.trans_le equal.le)
  · exact .inl (same.le.trans_lt lt)
  · exact .inr ⟨same.trans equal,smaller.trans low⟩

theorem removed_iff (s w : Tagged) (bs : Binary s.1) (bw : Binary w.1) :
    removedBy s w = true ↔ Entails s.1 w.1 ∧ (¬ Entails w.1 s.1 ∨ earlier w s = true) := by
  rw [removedBy,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  change (implies (s.1,w.1) = true ∧ (¬ implies (w.1,s.1) = true ∨ _)) ↔ _
  rw [JointPivot.implies_spec _ _ bs,JointPivot.implies_spec _ _ bw]

theorem removed_irrefl (a : Tagged) : removedBy a a = false := by
  simp [removedBy,earlier]

private theorem removed_trans {s w z : Tagged} (bs : Binary s.1) (bw : Binary w.1) (bz : Binary z.1)
    (sw : removedBy s w = true) (wz : removedBy w z = true) : removedBy s z = true := by
  obtain ⟨yes,first⟩ := (removed_iff s w bs bw).mp sw
  obtain ⟨also,next⟩ := (removed_iff w z bw bz).mp wz
  apply (removed_iff s z bs bz).mpr
  refine ⟨fun a m => also a (yes a m),?_⟩
  by_cases back : Entails z.1 s.1
  · have ws : Entails w.1 s.1 := fun a m => back a (also a m)
    have zw : Entails z.1 w.1 := fun a m => yes a (back a m)
    exact .inr (earlier_trans (next.resolve_left (fun no => no zw)) (first.resolve_left (fun no => no ws)))
  · exact .inl back

def keepTagged (xs : List Tagged) : List Tagged := xs.filter fun p => !(xs.any (removedBy p))

private theorem next_rank {xs : List Tagged} (valid : ∀ p ∈ xs, Binary p.1)
    {s w : Tagged} (hs : s ∈ xs) (hw : w ∈ xs) (sw : removedBy s w = true) :
    (xs.filter (removedBy w)).length < (xs.filter (removedBy s)).length := by
  have same : ((xs.filter (removedBy s)).filter (removedBy w)) = xs.filter (removedBy w) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p hp
    by_cases wp : removedBy w p = true
    · simp [wp,removed_trans (valid s hs) (valid w hw) (valid p hp) sw wp]
    · have no : removedBy w p = false := Bool.eq_false_iff.mpr wp
      simp [no]
  rw [← same]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨w,List.mem_filter.mpr ⟨hw,sw⟩,Bool.eq_false_iff.mp (removed_irrefl w)⟩

private theorem survivor {xs : List Tagged} (all : ∀ p ∈ xs, Binary p.1) {p : Tagged} (seen : p ∈ xs) :
    ∃ q ∈ keepTagged xs, Entails p.1 q.1 := by
  generalize eq : (xs.filter (removedBy p)).length = n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases killed : (xs.any (removedBy p)) = true
    · obtain ⟨q,hq,passes⟩ := List.any_eq_true.mp killed
      have smaller := (next_rank all seen hq passes).trans_eq eq
      obtain ⟨r,hr,qr⟩ := ih _ smaller hq rfl
      have pq := ((removed_iff p q (all p seen) (all q hq)).mp passes).1
      exact ⟨r,hr,fun a model => qr a (pq a model)⟩
    · exact ⟨p,List.mem_filter.mpr ⟨seen,by simp [killed]⟩,fun _ h => h⟩

def allBinary (fs : List (CNF Nat)) : Bool := fs.all fun f => f.all fun r => decide (r.length ≤ 2)

def prune (fs : List (CNF Nat)) : List (CNF Nat) :=
  if allBinary fs then (keepTagged fs.zipIdx).map Prod.fst else JointPivot.prune fs

private theorem checked_binary {fs : List (CNF Nat)} (checked : allBinary fs = true) : ∀ f ∈ fs, Binary f := by
  simpa [allBinary,List.all_eq_true] using checked

theorem prune_subset (fs : List (CNF Nat)) : prune fs ⊆ fs := by
  intro f hf
  by_cases h : allBinary fs = true
  · simp only [prune,h,ite_true] at hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hp).1
  · exact JointPivot.prune_subset fs (by simpa [prune,h] using hf)

theorem prune_length (fs : List (CNF Nat)) : (prune fs).length ≤ fs.length := by
  by_cases h : allBinary fs = true
  · simp only [prune,h,ite_true,List.length_map]
    exact (List.length_filter_le ..).trans_eq (List.length_zipIdx ..)
  · simpa [prune,h] using JointPivot.prune_length fs

theorem prune_eval (fs : List (CNF Nat)) (a : Nat → Bool) :
    (∃ f ∈ prune fs, f.eval a = true) ↔ ∃ f ∈ fs, f.eval a = true := by
  by_cases check : allBinary fs = true
  · constructor
    · exact fun ⟨f,hf,h⟩ => ⟨f,prune_subset fs hf,h⟩
    · rintro ⟨f,hf,good⟩
      have tagged : f ∈ fs.zipIdx.map Prod.fst := by rwa [List.zipIdx_map_fst]
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp tagged
      have all : ∀ q ∈ fs.zipIdx, Binary q.1 := fun q h => checked_binary check q.1 (List.fst_mem_of_mem_zipIdx h)
      obtain ⟨q,hq,pq⟩ := survivor all hp
      exact ⟨q.1,by simp only [prune,check,ite_true]; exact List.mem_map_of_mem hq,pq a good⟩
  · simpa [prune,check] using JointPivot.prune_eval fs a

private theorem earlier_total {fs : List (CNF Nat)} {p q : Tagged} (hp : p ∈ fs.zipIdx) (hq : q ∈ fs.zipIdx)
    (different : p ≠ q) : earlier p q = true ∨ earlier q p = true := by
  have apart : p.2 ≠ q.2 := by
    intro eq
    have a := (List.mem_zipIdx_iff_getElem?).mp hp
    have b := (List.mem_zipIdx_iff_getElem?).mp hq
    have forms : p.1 = q.1 := by
      rw [eq,b] at a
      exact (Option.some.inj a).symm
    exact different (Prod.ext forms eq)
  rw [earlier_iff,earlier_iff]
  rcases Nat.lt_trichotomy p.1.length q.1.length with lt | same | gt
  · exact .inl (.inl lt)
  · rcases Nat.lt_or_gt_of_ne apart with left | right
    · exact .inl (.inr ⟨same,left⟩)
    · exact .inr (.inr ⟨same.symm,right⟩)
  · exact .inr (.inl gt)

theorem kept_incomparable {fs : List (CNF Nat)} (checked : allBinary fs = true) {p q : Tagged}
    (hp : p ∈ keepTagged fs.zipIdx) (hq : q ∈ keepTagged fs.zipIdx) (apart : p ≠ q) :
    ¬ Entails p.1 q.1 := by
  obtain ⟨ps,px⟩ := List.mem_filter.mp hp
  obtain ⟨qs,qx⟩ := List.mem_filter.mp hq
  have bp := checked_binary checked _ (List.fst_mem_of_mem_zipIdx ps)
  have bq := checked_binary checked _ (List.fst_mem_of_mem_zipIdx qs)
  have notP : removedBy p q ≠ true := fun yes => by
    have found := List.any_eq_true.mpr ⟨q,qs,yes⟩
    simp [found] at px
  intro pq
  by_cases qp : Entails q.1 p.1
  · rcases earlier_total ps qs apart with left | right
    · have found := List.any_eq_true.mpr ⟨p,ps,(removed_iff q p bq bp).mpr ⟨qp,.inr left⟩⟩
      simp [found] at qx
    · exact notP ((removed_iff p q bp bq).mpr ⟨pq,.inr right⟩)
  · exact notP ((removed_iff p q bp bq).mpr ⟨pq,.inl qp⟩)

def phaseProduct (fs : List (CNF Nat)) : Nat :=
  ((slot fs 0).length * (slot fs 1).length) * ((slot fs 2).length * (slot fs 3).length)

def select (p : Input) : List (CNF Nat) :=
  let semantic := prune (pool p)
  let syntactic := JointPivot.prune (pool p)
  if phaseProduct semantic ≤ phaseProduct syntactic then semantic else syntactic

def summaryCount (p : Input) : Nat := phaseProduct (select p)

def eligible (p : Input) : Bool := decide (summaryCount p ≤ (localRows p).length)

def output (p : Input) : CNF Nat := outsideRows p ++ (emit (select p)).map List.dedup

theorem select_subset (p : Input) : select p ⊆ pool p := by
  simp only [select]
  split
  · exact prune_subset _
  · exact JointPivot.prune_subset _

theorem select_length (p : Input) : (select p).length ≤ 4 := by
  simp only [select]
  split
  · exact (prune_length _).trans (by rfl)
  · exact (JointPivot.prune_length _).trans (by rfl)

theorem select_sublist (p : Input) : (select p).Sublist (pool p) := by
  have literalOnly (xs : List (CNF Nat)) : (JointPivot.prune xs).Sublist xs :=
    List.filter_sublist.trans (List.dedup_sublist xs)
  have semantic (xs : List (CNF Nat)) : (prune xs).Sublist xs := by
    by_cases check : allBinary xs = true
    · simp only [prune,check,ite_true]
      have sub : (keepTagged xs.zipIdx).Sublist xs.zipIdx := List.filter_sublist
      simpa only [List.zipIdx_map_fst] using sub.map Prod.fst
    · simpa only [prune,check,Bool.false_eq_true,ite_false] using literalOnly xs
  simp only [select]
  split
  · exact semantic _
  · exact literalOnly _

theorem select_cost (p : Input) : summaryCount p ≤ JointPivot.summaryCount p := by
  simp only [summaryCount,select]
  split
  · assumption
  · exact le_rfl

theorem accepts_syntactic (p : Input) (h : JointPivot.eligible p = true) : eligible p = true :=
  decide_eq_true ((select_cost p).trans (of_decide_eq_true h))

theorem output_length (p : Input) : (output p).length = (outsideRows p).length + summaryCount p := by
  simp only [output,List.length_append,List.length_map,emit,PairProjection.disjoin_length,summaryCount,phaseProduct]

theorem output_rows {p : Input} (h : eligible p = true) : (output p).length ≤ p.1.length := by
  have split := (List.filter_append_perm (PairProjection.touches p.2) p.1).length_eq
  change (localRows p ++ outsideRows p).length = p.1.length at split
  rw [List.length_append] at split
  have small : summaryCount p ≤ (localRows p).length := of_decide_eq_true h
  rw [output_length]
  omega

theorem select_eval (p : Input) (a : Nat → Bool) :
    (∃ f ∈ select p, f.eval a = true) ↔ ∃ f ∈ pool p, f.eval a = true := by
  simp only [select]
  split
  · exact prune_eval _ a
  · exact JointPivot.prune_eval _ a

theorem output_exact (p : Input) (a : Nat → Bool) :
    (output p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  rw [output,CNF.eval_append,Bool.and_eq_true,JointPivot.emit_clean_eval _ (select_length p) a,
    select_eval,JointPivot.pool_eval,← Bool.and_eq_true,← CNF.eval_append]
  exact PairProjection.project_exact p a

theorem output_literals (p : Input) {l : Literal Nat} (found : l ∈ (output p).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 :=
  JointPivot.emitted_literals p _ (select_subset p) found

end CanonicalResidual.SemanticJointPivot

#print axioms CanonicalResidual.SemanticJointPivot.prune_eval
#print axioms CanonicalResidual.SemanticJointPivot.kept_incomparable
#print axioms CanonicalResidual.SemanticJointPivot.output_exact
#print axioms CanonicalResidual.SemanticJointPivot.accepts_syntactic
