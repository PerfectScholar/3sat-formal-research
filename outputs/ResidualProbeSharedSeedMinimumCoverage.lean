import ResidualProbeSharedSeedMinimumLists

/-! Same-size premature stopping and strict, unbounded removal of dominated supports. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Minimum.Lists.Coverage

open Cslib.Logic.PL ListTable

def closureCase (b : Bool) : Input :=
  ([[(0,false)],[(0,true),(1,true),(2,b)],[(1,false)],[(2,false)]],[[],[(2,true)]])

def stage (b : Bool) (n : Nat) : Rows :=
  let net := prepare (closureCase b)
  (round 1 net)^[n] (init 1 net).1

def emptyHit (n : Nat) : Bool := decision false (conflictsOf 1 (names (closureCase true)) (stage true n)) []

theorem size_stop_loses_refutation :
    (stage true 0).length = 6 ∧ (stage true 1).length = 6 ∧
      reversible (stage true 0) (stage true 1) = false ∧ emptyHit 1 = false ∧ emptyHit 2 = true := by
  decide +kernel

theorem flipped_control : batchMin 1 (closureCase true) = [true,true] ∧ batchMin 1 (closureCase false) = [false,true] := by
  decide +kernel

def pos (i : Nat) : Lit := (i,true)

def fan (n : Nat) : CNF Nat := (List.range n).map (fun i => [(i,false),pos n])

def withUnit (n : Nat) (addUnit : Bool) : CNF Nat := if addUnit then [pos 0] :: fan n else fan n

def fanPaths (n : Nat) : CNF Nat := (List.range (n+1)).map (fun i => [pos i])

def fanTable (n : Nat) (addUnit : Bool) : Table :=
  compile 1 (vocabulary (withUnit n addUnit) (fanPaths n)) (withUnit n addUnit)

private theorem fan_vocab (n : Nat) (addUnit : Bool) {i : Nat} (hi : i ≤ n) :
    pos i ∈ vocabulary (withUnit n addUnit) (fanPaths n) := by
  have query : [pos i] ∈ fanPaths n := List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  exact vocabulary_path _ query (by simp)

private theorem fan_rules {n i : Nat} (addUnit : Bool) (hi : i < n) :
    (pos n,[pos i]) ∈ rules (withUnit n addUnit) := by
  refine rules_iff.mpr ⟨[(i,false),pos n],?_,by simp,by simp [body,pos,opposite]⟩
  have present : [(i,false),pos n] ∈ fan n := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  cases addUnit <;> simp [withUnit,present]

private theorem singleton_start {f : CNF Nat} {vocab : Support} {l : Lit} (hl : l ∈ vocab) :
    (l,{l}) ∈ compile 1 vocab f := by
  apply start_in_compile
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l,hl,rfl⟩,?_⟩
  simp [fits,hl]

private theorem unary_lift {f : CNF Nat} {vocab : Support} {cap : Nat} {l p : Lit} {s : Support}
    (rule : (l,[p]) ∈ rules f) (head : l ∈ vocab) (evidence : (p,s) ∈ compile cap vocab f) :
    (l,s) ∈ compile cap vocab f := by
  have side := (domain_iff.mp (compile_inside cap vocab f evidence)).2
  have bodyReady : s ∈ combine cap (compile cap vocab f) [p] := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨(s,∅),Finset.mem_product.mpr ⟨bucket_iff.mpr evidence,by simp [combine]⟩,
      Finset.union_empty _⟩,side.2⟩
  rw [← compile_fixed cap vocab f]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨(l,[p]),rule,Finset.mem_image.mpr ⟨s,bodyReady,rfl⟩⟩,head,side⟩)

theorem fan_has_all_singletons (n : Nat) (addUnit : Bool) {i : Nat} (hi : i ≤ n) :
    (pos n,{pos i}) ∈ fanTable n addUnit := by
  by_cases same : i = n
  · subst i
    exact singleton_start (fan_vocab n addUnit le_rfl)
  · exact unary_lift (fan_rules addUnit (by omega)) (fan_vocab n addUnit le_rfl) (singleton_start (fan_vocab n addUnit hi))

private theorem root_empty (n : Nat) : (pos 0,∅) ∈ fanTable n true := by
  have roots : Derives (withUnit n true) [] (pos 0) := by
    exact .row (r := [pos 0]) (by simp [withUnit]) (by simp) (by simp)
  have allRows (r : Clause Nat) (used : r ∈ withUnit n true) (l : Lit) (hl : l ∈ r) :
      l ∈ vocabulary (withUnit n true) (fanPaths n) := vocabulary_source _ _ used hl
  obtain ⟨s,sub,used⟩ := compile_complete (cap := 1) allRows (by simp) (by simp) roots
  have empty : s = ∅ := Finset.subset_empty.mp (by simpa using sub)
  exact empty ▸ used

theorem fan_empty_with_unit {n : Nat} (h : 0 < n) : (pos n,∅) ∈ fanTable n true :=
  unary_lift (fan_rules true h) (fan_vocab n true le_rfl) (root_empty n)

theorem fan_has_only_empty_minimum {n : Nat} (h : 0 < n) (s : Support) :
    (pos n,s) ∈ minimal (fanTable n true) ↔ s = ∅ := by
  have found := fan_empty_with_unit h
  constructor
  · intro used
    by_contra nonempty
    exact (minimal_iff.mp used).2 ⟨∅,Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _,Ne.symm nonempty⟩,found⟩
  · rintro rfl
    apply minimal_iff.mpr
    refine ⟨found,?_⟩
    rintro ⟨_,sub,_⟩
    exact (Finset.not_ssubset_empty _ sub)

theorem signed_consequence_true {f : CNF Nat} {p : Clause Nat} {l : Lit} {a : Nat → Bool}
    (source : Derives f p l) (model : f.eval a = true) (given : ∀ x ∈ p,a x.1 = x.2) : a l.1 = l.2 := by
  induction source with
  | pin used => exact given _ used
  | @row r head present _ _ ih =>
    obtain ⟨q,hq,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r present)
    by_cases same : q = head
    · exact same ▸ truth
    · have wrong := ih q hq same
      change a q.1 = !q.2 at wrong
      cases sign : q.2 <;> simp [sign] at truth wrong <;> simp_all

theorem fan_no_empty_without_unit (n : Nat) : (pos n,∅) ∉ fanTable n false := by
  intro used
  have model : (withUnit n false).eval (fun _ => false) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(i,false),by simp,rfl⟩
  have bad := signed_consequence_true (compile_sound used) model (by simp)
  exact Bool.false_ne_true bad

theorem fan_keeps_every_singleton_without_unit (n : Nat) {i : Nat} (hi : i ≤ n) :
    (pos n,{pos i}) ∈ minimal (fanTable n false) := by
  refine minimal_iff.mpr ⟨fan_has_all_singletons n false hi,?_⟩
  rintro ⟨s,smaller,used⟩
  have count := Finset.card_lt_card smaller
  rw [Finset.card_singleton] at count
  have empty : s = ∅ := Finset.card_eq_zero.mp (by omega)
  exact fan_no_empty_without_unit n (empty ▸ used)

theorem fan_comparison (n : Nat) (h : 0 < n) :
    (∀ i ≤ n,(pos n,{pos i}) ∈ fanTable n true) ∧ (∀ s,(pos n,s) ∈ minimal (fanTable n true) ↔ s = ∅) ∧
    (∀ i ≤ n,(pos n,{pos i}) ∈ minimal (fanTable n false)) :=
  ⟨fun _ hi => fan_has_all_singletons n true hi,fan_has_only_empty_minimum h,
    fun _ hi => fan_keeps_every_singleton_without_unit n hi⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Minimum.Lists.Coverage
