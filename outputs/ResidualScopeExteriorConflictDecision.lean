import ResidualScopeExteriorConflictComponents

/-! Bounded checks are applied to the deduplicated subformulas. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents

open Cslib.Logic.PL

def results (cap : Nat) (q : Query) : List (Option Bool) :=
  (parts q).map (fun g => Polarity.check cap (g,q.2))

def merge (rs : List (Option Bool)) : Option Bool :=
  if rs.contains (some false) then some false else if rs.contains none then none else some true

def check (cap : Nat) (q : Query) : Option Bool :=
  if Polarity.binaryInside q.1 q.2 then merge (results cap q) else none

theorem merge_false (rs : List (Option Bool)) : merge rs = some false ↔ some false ∈ rs := by
  by_cases bad : some false ∈ rs <;> by_cases unresolved : none ∈ rs <;> simp [merge,bad,unresolved]

theorem merge_true (rs : List (Option Bool)) : merge rs = some true ↔ ∀ b ∈ rs, b = some true := by
  constructor
  · intro yes b present
    by_cases bad : some false ∈ rs
    · simp [merge,bad] at yes
    by_cases unresolved : none ∈ rs
    · simp [merge,bad,unresolved] at yes
    cases b with
    | none => contradiction
    | some k => cases k <;> simp_all
  · intro onlyYes
    have bad : some false ∉ rs := by
      intro found
      have impossible := onlyYes _ found
      contradiction
    have pending : none ∉ rs := by
      intro found
      have impossible := onlyYes _ found
      contradiction
    simp [merge,bad,pending]

theorem check_false_iff {cap : Nat} {q : Query} (narrow : Polarity.binaryInside q.1 q.2 = true) :
    check cap q = some false ↔ ∃ g ∈ parts q, Polarity.check cap (g,q.2) = some false := by
  rw [check,ite_eq_left narrow,merge_false,results,List.mem_map]

theorem check_true_iff {cap : Nat} {q : Query} (narrow : Polarity.binaryInside q.1 q.2 = true) :
    check cap q = some true ↔ ∀ g ∈ parts q, Polarity.check cap (g,q.2) = some true := by
  rw [check,ite_eq_left narrow,merge_true,results]
  constructor
  · intro yes g used
    exact yes _ (List.mem_map.mpr ⟨g,used,rfl⟩)
  · intro yes b used
    obtain ⟨g,found,rfl⟩ := List.mem_map.mp used
    exact yes g found

theorem check_exact {cap : Nat} {q : Query} {answer : Bool} (got : check cap q = some answer) :
    answer = true ↔ Universal q.1 q.2 := by
  have narrow : Polarity.binaryInside q.1 q.2 = true := by
    cases bit : Polarity.binaryInside q.1 q.2 <;> simp [check,bit] at got ⊢
  rw [universal_iff_parts narrow]
  cases answer
  · obtain ⟨g,used,bad⟩ := (check_false_iff narrow).mp got
    have no : ¬ (∀ h ∈ parts q, Universal h q.2) := fun yes =>
      Bool.false_ne_true ((Polarity.check_exact bad).mpr (yes g used))
    simp [no]
  · have yes := (check_true_iff narrow).mp got
    exact ⟨fun _ g used => (Polarity.check_exact (yes g used)).mp rfl,fun _ => rfl⟩

private theorem inner_trim (s b : List Nat) (r : Clause Nat) :
    inner s (r.filter fun l => s.contains l.1 || b.contains l.1) = inner s r := by
  simp only [inner,List.filter_filter]
  congr 1
  funext l
  cases s.contains l.1 <;> simp

theorem part_binary {q : Query} {g : CNF Nat} (selected : g ∈ parts q)
    (narrow : Polarity.binaryInside q.1 q.2 = true) :
    Polarity.binaryInside (Polarity.prepare (g,q.2)).1.1 q.2 = true := by
  apply (Polarity.binaryInside_exact ..).mpr
  intro r used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  rw [inner_trim]
  exact (Polarity.binaryInside_exact ..).mp narrow c (part_subset selected hc)

theorem part_bipolar_le {q : Query} {g : CNF Nat} (selected : g ∈ parts q) :
    (Polarity.bipolar g q.2).length ≤ (Polarity.bipolar q.1 q.2).length := by
  have transfer (v : Nat) (sign : Bool) (found : PureSweep.occurs g (v,sign) = true) :
      PureSweep.occurs q.1 (v,sign) = true := by
    obtain ⟨r,used,mem⟩ := (PureSweep.occurs_iff ..).mp found
    exact (PureSweep.occurs_iff ..).mpr ⟨r,part_subset selected used,mem⟩
  have distinct (f : CNF Nat) : (Polarity.bipolar f q.2).Nodup :=
    List.filter_sublist.nodup (CNF.nodup_distinctVars f)
  rw [← List.toFinset_card_of_nodup (distinct g),← List.toFinset_card_of_nodup (distinct q.1)]
  apply Finset.card_le_card
  intro v used
  obtain ⟨outside,neg,pos⟩ := (Polarity.bipolar_iff g q.2 v).mp (List.mem_toFinset.mp used)
  exact List.mem_toFinset.mpr ((Polarity.bipolar_iff q.1 q.2 v).mpr
    ⟨outside,transfer v false neg,transfer v true pos⟩)

theorem check_ready {cap : Nat} {q : Query} (narrow : Polarity.binaryInside q.1 q.2 = true)
    (covered : ∀ g ∈ parts q, 2^(Polarity.bipolar g q.2).length ≤ cap) : (check cap q).isSome = true := by
  have full : none ∉ results cap q := by
    intro seen
    obtain ⟨g,selected,lost⟩ := List.mem_map.mp seen
    have reported := (Polarity.check_ready cap (g,q.2)).mpr ⟨covered g selected,part_binary selected narrow⟩
    simp [lost] at reported
  by_cases bad : some false ∈ results cap q <;> simp [check,narrow,merge,bad,full]

def probeCount (cap : Nat) (q : Query) : Nat :=
  ((parts q).map (fun g => (interior cap (Polarity.bipolar g q.2)).length)).sum

theorem probe_count_le (cap : Nat) (q : Query) (k : Nat)
    (localBound : ∀ g ∈ parts q, (Polarity.bipolar g q.2).length ≤ k) :
    probeCount cap q ≤ (q.1.length + (potential q).numVars) * 2^k := by
  have each (g : CNF Nat) (hg : g ∈ parts q) : (interior cap (Polarity.bipolar g q.2)).length ≤ 2^k := by
    rw [interior_count]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold interiorWidth
    split
    · exact localBound g hg
    · exact Nat.zero_le _
  have sumBound (items : List (CNF Nat)) (sub : items ⊆ parts q) :
      (items.map (fun g => (interior cap (Polarity.bipolar g q.2)).length)).sum ≤ items.length * 2^k := by
    induction items with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (each g (sub (by simp))) (ih (fun x hx => sub (by simp [hx])))).trans_eq (Nat.add_comm ..)
  exact (sumBound _ (fun _ h => h)).trans (Nat.mul_le_mul_right _ (parts_count q))

end CanonicalResidual.PinSummary.ExteriorScope.ConflictComponents
