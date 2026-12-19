import ResidualProbeSharedSeedPairCoverRookDemandShared

/-! Discharge a leaf by a constant payment and a nonnegative credit at its neighbor. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit

open Function
open TwinQuotient (WeightedQuery readWeight weightedWithin)
open CoverPlateau (score)

def lowerWeight (weights : Edges) (u credit : Nat) : Edges :=
  weights.map fun e => (e.1,if e.1 == u then e.2-credit else e.2)

theorem lower_read (weights : Edges) (u credit v : Nat) :
    readWeight (lowerWeight weights u credit) v =
      if v = u then readWeight weights v - credit else readWeight weights v := by
  induction weights with
  | nil => by_cases eq : v = u <;> simp [readWeight,lowerWeight,eq]
  | cons e rest ih =>
    obtain ⟨x,w⟩ := e
    by_cases matchName : x = v
    · subst x
      simp [readWeight,lowerWeight]
    · simpa [readWeight,lowerWeight,matchName] using ih

private theorem score_erase (weights : Edges) (s : Finset Nat) (v : Nat) :
    score weights (s.erase v) + (if v ∈ s then readWeight weights v else 0) = score weights s := by
  by_cases h : v ∈ s
  · simpa [h,score] using (Finset.sum_erase_add s (readWeight weights) h)
  · simp [h]

theorem lower_score {weights : Edges} {u credit : Nat} (legal : credit ≤ readWeight weights u)
    (s : Finset Nat) : score (lowerWeight weights u credit) s + (if u ∈ s then credit else 0) = score weights s := by
  have same : score (lowerWeight weights u credit) (s.erase u) = score weights (s.erase u) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [lower_read,(Finset.mem_erase.mp hx).1]
  have before := score_erase weights s u
  have after := score_erase (lowerWeight weights u credit) s u
  rw [same] at after
  simp only [lower_read,ite_true] at after
  by_cases member : u ∈ s
  · simp only [member,ite_true] at before after ⊢
    omega
  · simp only [member,ite_false,Nat.add_zero] at before after ⊢
    omega

structure IsLeaf (g : Edges) (v u : Nat) : Prop where
  distinct : v ≠ u
  neighbors : Pivot.neighbors g v = [u]

theorem IsLeaf.incident {g : Edges} {v u x : Nat} (tip : IsLeaf g v u)
    (hit : (v,x) ∈ g ∨ (x,v) ∈ g) : x = u := by
  have present := Pivot.neighbors_iff.mpr hit
  rw [tip.neighbors] at present
  exact List.mem_singleton.mp present

theorem IsLeaf.edge {g : Edges} {v u : Nat} (tip : IsLeaf g v u) : (v,u) ∈ g ∨ (u,v) ∈ g :=
  Pivot.neighbors_iff.mp (by simp [tip.neighbors])

private theorem erase_covers {g : Edges} {v : Nat} {s : Finset Nat}
    (cover : edgeCover (Pivot.drop g [v]) s) : edgeCover (Pivot.drop g [v]) (s.erase v) := by
  intro e he
  have left : e.1 ≠ v := by simpa using (Pivot.drop_iff.mp he).2.1
  have right : e.2 ≠ v := by simpa using (Pivot.drop_iff.mp he).2.2
  exact (cover e he).imp (fun h => Finset.mem_erase.mpr ⟨left,h⟩) (fun h => Finset.mem_erase.mpr ⟨right,h⟩)

private theorem restore_covers {g : Edges} {v u : Nat} {s : Finset Nat} (tip : IsLeaf g v u)
    (cover : edgeCover (Pivot.drop g [v]) s) (met : u ∈ s ∨ v ∈ s) : edgeCover g s := by
  intro e he
  obtain ⟨a,b⟩ := e
  by_cases left : a = v
  · subst a
    have same := tip.incident (.inl he)
    exact met.elim (fun h => .inr (same.symm ▸ h)) Or.inl
  by_cases right : b = v
  · subst b
    have same := tip.incident (.inr he)
    exact met.elim (fun h => .inl (same.symm ▸ h)) Or.inr
  exact cover _ (Pivot.drop_iff.mpr ⟨he,by simpa using left,by simpa using right⟩)

def payment (weights : Edges) (v u : Nat) : Nat := min (readWeight weights v) (readWeight weights u)

def eraseLeaf (q : WeightedQuery) (v u : Nat) : WeightedQuery :=
  let credit := payment q.1.2 v u
  ((Pivot.drop q.1.1 [v],lowerWeight q.1.2 u credit),q.2-credit)

theorem erase_leaf_exact {q : WeightedQuery} {v u : Nat} (tip : IsLeaf q.1.1 v u) :
    weightedWithin q ↔ payment q.1.2 v u ≤ q.2 ∧ weightedWithin (eraseLeaf q v u) := by
  let weights := q.1.2
  let credit := payment weights v u
  let reduced := lowerWeight weights u credit
  have atU : credit ≤ readWeight weights u := Nat.min_le_right .. 
  have atV : credit ≤ readWeight weights v := Nat.min_le_left .. 
  constructor
  · rintro ⟨s,hit,cost⟩
    let t := s.erase v
    have restricted : edgeCover (Pivot.drop q.1.1 [v]) t :=
      erase_covers (fun e he => hit e (Pivot.drop_iff.mp he).1)
    have met : u ∈ s ∨ v ∈ s := tip.edge.elim (fun e => (hit _ e).symm) (hit _)
    have shift := lower_score atU t
    have erase := score_erase weights s v
    change score reduced t + (if u ∈ t then credit else 0) = score weights t at shift
    change score weights t + (if v ∈ s then readWeight weights v else 0) = score weights s at erase
    change score weights s ≤ q.2 at cost
    have fits : score reduced t + credit ≤ q.2 := by
      by_cases selected : u ∈ s
      · have kept : u ∈ t := Finset.mem_erase.mpr ⟨tip.distinct.symm,selected⟩
        simp only [kept,ite_true] at shift
        have smaller : score weights t ≤ score weights s := Finset.sum_le_sum_of_subset (Finset.erase_subset v s)
        omega
      · have missed : u ∉ t := fun h => selected (Finset.mem_erase.mp h).2
        have leafSelected := met.resolve_left selected
        simp only [missed,ite_false,Nat.add_zero] at shift
        simp only [leafSelected,ite_true] at erase
        omega
    refine ⟨by change credit ≤ q.2; omega,t,restricted,?_⟩
    change score reduced t ≤ q.2-credit
    omega
  · rintro ⟨small,t,hit,price⟩
    let s := t.erase v
    have kept : edgeCover (Pivot.drop q.1.1 [v]) s := erase_covers hit
    have shifted := lower_score atU s
    change score reduced s + (if u ∈ s then credit else 0) = score weights s at shifted
    have mono : score reduced s ≤ score reduced t := Finset.sum_le_sum_of_subset (Finset.erase_subset v t)
    change score reduced t ≤ q.2-credit at price
    change credit ≤ q.2 at small
    by_cases chosen : u ∈ s
    · refine ⟨s,restore_covers tip kept (.inl chosen),?_⟩
      simp only [chosen,ite_true] at shifted
      change score weights s ≤ q.2
      omega
    · simp only [chosen,ite_false,Nat.add_zero] at shifted
      by_cases leafCheaper : readWeight weights v ≤ readWeight weights u
      · have eq : credit = readWeight weights v := Nat.min_eq_left leafCheaper
        have absent : v ∉ s := Finset.notMem_erase _ _
        refine ⟨insert v s,restore_covers tip (fun e he => (kept e he).imp
          Finset.mem_insert_of_mem Finset.mem_insert_of_mem) (.inr (Finset.mem_insert_self ..)),?_⟩
        have sum : score weights (insert v s) = readWeight weights v + score weights s := Finset.sum_insert absent
        change score weights (insert v s) ≤ q.2
        omega
      · have eq : credit = readWeight weights u := Nat.min_eq_right (by omega)
        refine ⟨insert u s,restore_covers tip (fun e he => (kept e he).imp
          Finset.mem_insert_of_mem Finset.mem_insert_of_mem) (.inl (Finset.mem_insert_self ..)),?_⟩
        have sum : score weights (insert u s) = readWeight weights u + score weights s := Finset.sum_insert chosen
        change score weights (insert u s) ≤ q.2
        omega

def tipAt (g : Edges) (v : Nat) : Option Nat :=
  let ns := Pivot.neighbors g v
  let u := ns.headD 0
  if ns.length == 1 && v != u then some u else none

theorem tip_at_exact {g : Edges} {v u : Nat} : tipAt g v = some u ↔ IsLeaf g v u := by
  cases neighbors : Pivot.neighbors g v with
  | nil =>
    exact ⟨fun h => by simp [tipAt,neighbors] at h,fun h => by have eq := h.neighbors; simp [neighbors] at eq⟩
  | cons y rest =>
    cases rest with
    | nil =>
      have form : tipAt g v = (if v != y then some y else none) := by simp [tipAt,neighbors]
      constructor
      · intro built
        rw [form] at built
        by_cases apart : v = y
        · simp [apart] at built
        · have eq : y = u := by simpa [apart] using built
          exact eq ▸ ⟨apart,neighbors⟩
      · intro cert
        have eq : y = u := List.singleton_inj.mp (neighbors.symm.trans cert.neighbors)
        subst y
        simp [tipAt,neighbors,cert.distinct]
    | cons z tail =>
      exact ⟨fun h => by simp [tipAt,neighbors] at h,fun h => by have eq := h.neighbors; simp [neighbors] at eq⟩

def findLeaf (g : Edges) : Option (Nat × Nat) :=
  (vertices g).findSome? (fun v => (tipAt g v).map (v,·))

theorem find_leaf_valid {g : Edges} {e : Nat × Nat} (h : findLeaf g = some e) :
    IsLeaf g e.1 e.2 := by
  obtain ⟨v,_,found⟩ := List.exists_of_findSome?_eq_some h
  cases hTip : tipAt g v with
  | none => simp [hTip] at found
  | some u =>
    have eq : (v,u) = e := by simpa [hTip] using found
    exact eq ▸ tip_at_exact.mp hTip

theorem find_leaf_none (g : Edges) : findLeaf g = none ↔
    ∀ v ∈ vertices g, ∀ u, ¬ IsLeaf g v u := by
  rw [findLeaf,List.findSome?_eq_none_iff]
  constructor
  · intro no v hv u tip
    simpa [(tip_at_exact.mpr tip)] using no v hv
  · intro no v hv
    cases h : tipAt g v with
    | none => rfl
    | some u => exact (no v hv u (tip_at_exact.mp h)).elim

def takeStep (q : WeightedQuery) (edge : Nat × Nat) : Option WeightedQuery :=
  if payment q.1.2 edge.1 edge.2 ≤ q.2 then some (eraseLeaf q edge.1 edge.2) else none

def step (state : Option WeightedQuery) : Option WeightedQuery :=
  state.bind fun q => (findLeaf q.1.1).elim (some q) (takeStep q)

def Holds (state : Option WeightedQuery) : Prop := state.elim False weightedWithin

theorem step_exact (state : Option WeightedQuery) : Holds (step state) ↔ Holds state := by
  cases state with
  | none => rfl
  | some q =>
    cases found : findLeaf q.1.1 with
    | none => simp [step,found]
    | some e =>
      have equiv := erase_leaf_exact (q := q) (find_leaf_valid found)
      by_cases enough : payment q.1.2 e.1 e.2 ≤ q.2
      · simpa [step,Holds,found,takeStep,enough] using equiv.symm
      · have no : ¬ weightedWithin q := fun h => enough (equiv.mp h).1
        simp [step,Holds,found,takeStep,enough,no]

private theorem leaf_drop_shorter {g : Edges} {v u : Nat} (tip : IsLeaf g v u) :
    (Pivot.drop g [v]).length < g.length := by
  have sub : (Pivot.drop g [v]).Sublist g := List.filter_sublist
  have changed : Pivot.drop g [v] ≠ g := by
    intro eq
    rcases tip.edge with left | right
    · have h : (v,u) ∈ Pivot.drop g [v] := eq.symm ▸ left
      exact (Pivot.drop_iff.mp h).2.1 (by simp)
    · have h : (u,v) ∈ Pivot.drop g [v] := eq.symm ▸ right
      exact (Pivot.drop_iff.mp h).2.2 (by simp)
  exact lt_of_le_of_ne sub.length_le (fun eq => changed (sub.eq_of_length eq))

def fuel (state : Option WeightedQuery) : Nat := state.elim 0 (fun q => q.1.1.length)

theorem step_progress {state : Option WeightedQuery} (changed : step state ≠ state) :
    fuel (step state) < fuel state := by
  cases state with
  | none => exact (changed rfl).elim
  | some q =>
    cases found : findLeaf q.1.1 with
    | none => exact (changed (by simp [step,found])).elim
    | some edge =>
      have short := leaf_drop_shorter (find_leaf_valid found)
      by_cases enough : payment q.1.2 edge.1 edge.2 ≤ q.2
      · simpa [fuel,step,found,takeStep,enough,eraseLeaf] using short
      · simp [fuel,step,found,takeStep,enough]
        omega

private theorem stable {x : Option WeightedQuery} {n : Nat} (safe : fuel x ≤ n) :
    step (step^[n] x) = step^[n] x := by
  induction n generalizing x with
  | zero =>
    change step x = x
    by_contra h
    have lower := step_progress h
    omega
  | succ n ih =>
    by_cases unchanged : step x = x
    · have all (k : Nat) : step^[k] x = x := by
        induction k with
        | zero => rfl
        | succ k hk => simpa only [Function.iterate_succ_apply',hk] using unchanged
      rw [all,unchanged]
    · rw [Function.iterate_succ_apply]
      exact ih (by have := step_progress unchanged; omega)

def reduce (q : WeightedQuery) : Option WeightedQuery := step^[q.1.1.length] (some q)

theorem reduce_exact (q : WeightedQuery) : Holds (reduce q) ↔ weightedWithin q := by
  have keeps (n : Nat) (start : Option WeightedQuery) : Holds (step^[n] start) ↔ Holds start := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact (step^[n] start)).trans ih
  exact keeps _ _

theorem reduce_fixed (q : WeightedQuery) : step (reduce q) = reduce q :=
  stable (show fuel (some q) ≤ q.1.1.length from Nat.le_refl _)

private theorem iterate_sublist {n : Nat} {q r : WeightedQuery} (h : step^[n] (some q) = some r) :
    r.1.1.Sublist q.1.1 := by
  induction n generalizing r with
  | zero =>
    have eq : q = r := Option.some.inj h
    exact eq ▸ List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases before : step^[n] (some q) with
    | none => simp [before,step] at h
    | some p =>
      have earlier := ih before
      cases found : findLeaf p.1.1 with
      | none =>
        have eq : p = r := by simpa [before,step,found] using h
        exact eq ▸ earlier
      | some e =>
        rw [before] at h
        simp only [step,Option.bind_some,found,Option.elim_some,takeStep] at h
        split at h
        · have eq := Option.some.inj h
          exact eq ▸ (List.filter_sublist.trans earlier)
        · contradiction

theorem reduced_sublist {q r : WeightedQuery} (h : reduce q = some r) : r.1.1.Sublist q.1.1 :=
  iterate_sublist h

theorem reduced_no_leaf {q r : WeightedQuery} (h : reduce q = some r) : findLeaf r.1.1 = none := by
  by_contra active
  cases found : findLeaf r.1.1 with
  | none => exact active found
  | some e =>
    have unchanged : step (some r) = some r := by simpa only [h] using reduce_fixed q
    unfold step at unchanged
    simp only [Option.bind_some,found,Option.elim_some,takeStep] at unchanged
    split at unchanged
    · have same := congrArg (fun p : WeightedQuery => p.1.1.length) (Option.some.inj unchanged)
      have short := leaf_drop_shorter (find_leaf_valid found)
      change (Pivot.drop r.1.1 [e.1]).length = r.1.1.length at same
      omega
    · contradiction

def solve (q : WeightedQuery) : Option Bool :=
  (reduce q).elim (some false) (fun rest => if rest.1.1.isEmpty then some true else RookDemandShared.solve rest)

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  have exact' := reduce_exact q
  cases reduced : reduce q with
  | none =>
    have notWithin : ¬ weightedWithin q := by simpa only [reduced,Holds,Option.elim_none] using exact'.mpr
    have eq : false = b := by simpa only [solve,reduced,Option.elim_none,Option.some.injEq] using answer
    subst b
    simp [notWithin]
  | some rest =>
    have equiv : weightedWithin rest ↔ weightedWithin q := by simpa [reduced,Holds] using exact'
    by_cases empty : rest.1.1 = []
    · have within : weightedWithin rest := ⟨∅,by simp [edgeCover,empty],by simp⟩
      have eq : true = b := by simpa only [solve,reduced,Option.elim_some,empty,List.isEmpty_nil,ite_true,
        Option.some.injEq] using answer
      subst b
      exact ⟨fun _ => equiv.mp within,fun _ => rfl⟩
    · have notEmpty : rest.1.1.isEmpty = false := by simp [empty]
      have result : RookDemandShared.solve rest = some b := by
        simpa only [solve,reduced,Option.elim_some,notEmpty,Bool.false_eq_true,ite_false] using answer
      exact (RookDemandShared.solve_exact result).trans equiv

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.LeafCredit
