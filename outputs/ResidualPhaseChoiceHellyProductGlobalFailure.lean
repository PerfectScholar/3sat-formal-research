import ResidualPhaseChoiceHellyProductDistinctNative

/-! A clause per surviving pivot witness requires an exterior choice that
this witness fails to support. Negative pairs enforce mutual coherence. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open Barrier.Entry (key key_injective)
open WideRelativeCompletion.PairCompatibility

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def pool (d : Data) : List Choice := d.2.2.dedup

def witnesses (d : Data) : List Lit := d.1.2.1.dedup

def missing (d : Data) (w : Lit) : Clause Nat :=
  ((pool d).filter fun a => !supports d.1 w a).map fun a => (key a,true)

def forbidden (d : Data) (a : Choice) : List Choice :=
  (pool d).filter fun b => !coherent d.2.1 a b

def deniedPair (a b : Choice) : Clause Nat := [(key a,false),(key b,false)]

def binary (d : Data) : CNF Nat :=
  (pool d).flatMap fun a => (forbidden d a).map (deniedPair a)

def demands (d : Data) : CNF Nat := (witnesses d).map (missing d)

def compile (d : Data) : CNF Nat := binary d ++ demands d

private theorem active (d : Data) (u : Nat → Bool) (a : Choice) :
    a ∈ (pool d).filter (fun a => u (key a)) ↔ a ∈ d.2.2 ∧ u (key a) = true := by
  simp only [pool,List.mem_filter,List.mem_dedup]

private theorem not_true_iff_false (b : Bool) : (!b) = true ↔ b = false := by
  cases b <;> decide

theorem missing_exact (d : Data) (w : Lit) (u : Nat → Bool) :
    (missing d w).eval u = true ↔
      ∃ a ∈ d.2.2, u (key a) = true ∧ supports d.1 w a = false := by
  constructor
  · intro yes
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    obtain ⟨live,excluded⟩ := List.mem_filter.mp ha
    exact ⟨a,List.mem_dedup.mp live,on,(not_true_iff_false _).mp excluded⟩
  · rintro ⟨a,ha,on,excluded⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(key a,true),
      List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_dedup.mpr ha,(not_true_iff_false _).mpr excluded⟩),on⟩

private theorem denied_exact (a b : Choice) (u : Nat → Bool) :
    (deniedPair a b).eval u = true ↔ ¬ (u (key a) = true ∧ u (key b) = true) := by
  cases ha : u (key a) <;> cases hb : u (key b) <;>
    simp [deniedPair,Clause.eval_cons,Clause.eval_nil,Literal.eval,ha,hb]

theorem binary_exact (d : Data) (u : Nat → Bool) :
    (binary d).eval u = true ↔
      ∀ a ∈ d.2.2, ∀ b ∈ d.2.2, u (key a) = true → u (key b) = true → coherent d.2.1 a b = true := by
  constructor
  · intro model a ha b hb on othersOn
    apply Bool.eq_true_of_not_eq_false
    intro excluded
    have row : deniedPair a b ∈ binary d :=
      List.mem_flatMap.mpr ⟨a,List.mem_dedup.mpr ha,List.mem_map_of_mem
        (List.mem_filter.mpr ⟨List.mem_dedup.mpr hb,(not_true_iff_false _).mpr excluded⟩)⟩
    exact (denied_exact a b u).mp ((CNF.eval_eq_true_iff ..).mp model _ row) ⟨on,othersOn⟩
  · intro agree
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨a,ha,where_⟩ := List.mem_flatMap.mp hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp where_
    obtain ⟨live,excluded⟩ := List.mem_filter.mp hb
    exact (denied_exact a b u).mpr fun ⟨left,right⟩ =>
      Bool.false_ne_true (((not_true_iff_false _).mp excluded).symm.trans
        (agree a (List.mem_dedup.mp ha) b (List.mem_dedup.mp live) left right))

theorem compile_model (d : Data) (u : Nat → Bool) :
    (compile d).eval u = true ↔
      (∀ a ∈ d.2.2, ∀ b ∈ d.2.2, u (key a) = true → u (key b) = true → coherent d.2.1 a b = true) ∧
      ∀ w ∈ d.1.2.1, ∃ a ∈ d.2.2, u (key a) = true ∧ supports d.1 w a = false := by
  rw [compile,CNF.eval_append,Bool.and_eq_true,binary_exact]
  simp only [demands,witnesses,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_dedup,missing_exact]

private def encodeSelection (q : List Choice) (v : Nat) : Bool :=
  q.any fun a => key a == v

private theorem selection_exact (q : List Choice) (a : Choice) :
    encodeSelection q (key a) = true ↔ a ∈ q := by
  constructor
  · intro yes
    obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp yes
    exact key_injective (beq_iff_eq.mp eq) ▸ hb
  · intro source
    exact List.any_eq_true.mpr ⟨a,source,beq_iff_eq.mpr rfl⟩

theorem compile_exact (d : Data) : (compile d).Satisfiable ↔ ¬ AllCoherent d := by
  constructor
  · rintro ⟨u,model⟩ covered
    let q := (pool d).filter (fun a => u (key a))
    obtain ⟨fit,fail⟩ := (compile_model d u).mp model
    have alive (a : Choice) (ha : a ∈ q) : a ∈ d.2.2 := ((active d u a).mp ha).1
    have on (a : Choice) (ha : a ∈ q) : u (key a) = true := ((active d u a).mp ha).2
    obtain ⟨w,hw,witness⟩ := covered q alive (fun a ha b hb => fit a (alive a ha) b (alive b hb) (on a ha) (on b hb))
    obtain ⟨a,ha,yes,no⟩ := fail w hw
    exact Bool.false_ne_true (no.symm.trans (witness a ((active d u a).mpr ⟨ha,yes⟩)))
  · classical
    intro notAll
    by_contra noModel
    apply notAll
    intro q alive fit
    by_contra failure
    have noSupport (w : Lit) (used : w ∈ d.1.2.1) : ∃ a ∈ q, supports d.1 w a = false := by
      by_contra absolute
      exact failure ⟨w,used,fun a ha => Bool.eq_true_of_not_eq_false (fun off => absolute ⟨a,ha,off⟩)⟩
    let u := encodeSelection q
    apply noModel
    refine ⟨u,(compile_model d u).mpr ⟨?_,?_⟩⟩
    · intro a _ b _ first second
      exact fit a ((selection_exact q a).mp first) b ((selection_exact q b).mp second)
    · intro w used
      obtain ⟨a,ha,no⟩ := noSupport w used
      exact ⟨a,alive a ha,(selection_exact q a).mpr ha,no⟩

theorem compile_clause_bound (d : Data) :
    (compile d).length ≤ (pool d).length * (pool d).length + (witnesses d).length := by
  have each (a : Choice) : ((forbidden d a).map (deniedPair a)).length ≤ (pool d).length := by
    simp only [List.length_map,forbidden]
    exact List.length_filter_le _ _
  have rawCount (xs : List Choice) :
      (xs.flatMap fun a => (forbidden d a).map (deniedPair a)).length ≤ xs.length * (pool d).length := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add (each a) ih |>.trans_eq (Nat.add_comm _ _)
  simp only [compile,binary,demands,List.length_append,List.length_map]
  exact Nat.add_le_add_right (rawCount (pool d)) _

theorem witness_dominance_clause {d : Data} {w v : Lit}
    (includes : MaximalSupports.signature d w ⊆ MaximalSupports.signature d v) :
    missing (MaximalSupports.compress d) v ⊆ missing d w := by
  intro l found
  obtain ⟨a,present,rfl⟩ := List.mem_map.mp found
  obtain ⟨inPool,denied⟩ := List.mem_filter.mp present
  have live : a ∈ d.2.2 := List.mem_dedup.mp inPool
  have no : supports d.1 w a = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have lift := (MaximalSupports.mem_signature.mp (includes
      (MaximalSupports.mem_signature.mpr ⟨live,yes⟩))).2
    have miss := (not_true_iff_false _).mp denied
    exact Bool.false_ne_true (miss.symm.trans lift)
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨inPool,(not_true_iff_false _).mpr no⟩)

theorem compact_masks_subsume {d : Data} {w : Lit} (used : w ∈ witnesses d) :
    ∃ v ∈ witnesses (MaximalSupports.compress d),
      missing (MaximalSupports.compress d) v ⊆ missing d w := by
  obtain ⟨v,hv,includes⟩ := MaximalSupports.some_retained_extends (List.mem_dedup.mp used)
  exact ⟨v,List.mem_dedup.mpr hv,witness_dominance_clause includes⟩

private theorem eval_of_subclause {r s : Clause Nat} (include_ : r ⊆ s) {u : Nat → Bool}
    (yes : r.eval u = true) : s.eval u = true := by
  obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,include_ used,on⟩

theorem compact_compile_eval (d : Data) (u : Nat → Bool) :
    (compile (MaximalSupports.compress d)).eval u = (compile d).eval u := by
  apply Bool.eq_iff_iff.mpr
  simp only [compile,CNF.eval_append,Bool.and_eq_true]
  change ((binary d).eval u = true ∧ (demands (MaximalSupports.compress d)).eval u = true) ↔ _
  apply and_congr_right
  intro _
  simp only [demands,CNF.eval_eq_true_iff,List.forall_mem_map]
  constructor
  · intro model w used
    obtain ⟨v,hv,sub⟩ := compact_masks_subsume used
    exact eval_of_subclause sub (model v hv)
  · intro model v hv
    have used : v ∈ witnesses d :=
      List.mem_dedup.mpr (MaximalSupports.retained_subset d (List.mem_dedup.mp hv))
    exact model v used

theorem compact_compile_exact (d : Data) :
    (compile (MaximalSupports.compress d)).Satisfiable ↔ (compile d).Satisfiable :=
  exists_congr (fun u => by rw [compact_compile_eval])

theorem hard_image_exact (f : CNF Nat) :
    (compile (Barrier.DistinctEntry.reduceDistinct f)).Satisfiable ↔ f ∈ ThreeSAT :=
  (compile_exact _).trans (Barrier.DistinctEntry.reduce_distinct_exact f)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure

