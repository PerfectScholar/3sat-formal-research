import ResidualProbeSharedSeedPairCoverTwoPortEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Closure

open Function
open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (score listScore ports)
open Gadget (Slots labels)

def mass (q : WeightedQuery) : Nat := listScore q.1.2 (vertices q.1.1)

theorem mass_eq_score (q : WeightedQuery) : mass q = score q.1.2 (vertices q.1.1).toFinset :=
  CoverPlateau.listScore_eq _ (List.nodup_dedup _)

private theorem ports_old {g : Edges} {xs : List Nat} {x : Nat} (h : x ∈ ports g xs) :
    x ∈ vertices g := by
  obtain ⟨_,y,_,attach⟩ := CoverPlateau.mem_ports.mp h
  exact vertices_iff.mpr (attach.elim (fun h => ⟨(x,y),h,.inl rfl⟩)
    (fun h => ⟨(y,x),h,.inr rfl⟩))

private theorem gadget_endpoint {u v : Nat} {s : Slots} {p : Pieces} {e : Nat × Nat} {x : Nat}
    (he : e ∈ Gadget.edges u v s p) (side : x = e.1 ∨ x = e.2) :
    (x = u ∨ x = v) ∨
      (x ∈ labels s ∧ ((u,x) ∈ Gadget.edges u v s p ∨ (v,x) ∈ Gadget.edges u v s p)) := by
  cases style : p.series <;> simp [Gadget.edges,style] at he
  · rcases he with rfl | rfl | rfl | rfl <;> rcases side with rfl | rfl <;> simp [Gadget.edges,labels,style]
  · rcases he with rfl | rfl | rfl | rfl | rfl <;>
      rcases side with rfl | rfl <;> simp [Gadget.edges,labels,style]

theorem contract_names {q : WeightedQuery} {xs : List Nat} {u v : Nat} {s : Slots} (t : Prices)
    (boundary : ports q.1.1 xs = [u,v]) (slots : labels s ⊆ xs) (scope : xs ⊆ vertices q.1.1) :
    vertices (contract q xs u v s t).1.1 ⊆ vertices q.1.1 := by
  intro x hx
  obtain ⟨e,he,side⟩ := vertices_iff.mp hx
  change e ∈ Pivot.drop q.1.1 xs ++ Gadget.edges u v s (code t) at he
  rcases List.mem_append.mp he with keep | added
  · exact vertices_iff.mpr ⟨e,(Pivot.drop_iff.mp keep).1,side⟩
  · rcases gadget_endpoint added side with (rfl | rfl) | ⟨hl,_⟩
    · exact ports_old (g := q.1.1) (xs := xs) (by simp [boundary])
    · exact ports_old (g := q.1.1) (xs := xs) (by simp [boundary])
    · exact scope (slots hl)

private theorem all_region {q : WeightedQuery} {xs : List Nat} {u v : Nat} {t : Prices}
    (profile : Profile q.1.1 q.1.2 xs u v t) : t.both ≤ score q.1.2 xs.toFinset := by
  apply (profile true true).lower
  refine ⟨Finset.Subset.rfl,fun _ hp => List.mem_toFinset.mpr
    (pins_inside _ _ _ _ _ _ (List.mem_toFinset.mp hp)),?_⟩
  intro e he
  exact .inl (List.mem_toFinset.mpr (CoverPlateau.mem_inner.mp he).2.1)

theorem contract_mass {q : WeightedQuery} {xs : List Nat} {u v : Nat} {s : Slots} {t : Prices}
    (boundary : ports q.1.1 xs = [u,v]) (valid : (labels s).Nodup) (slots : labels s ⊆ xs)
    (scope : xs ⊆ vertices q.1.1) (profile : Profile q.1.1 q.1.2 xs u v t) :
    (code t).fixed + mass (contract q xs u v s t) ≤ mass q := by
  let p := code t
  let outside := (vertices q.1.1).toFinset \ xs.toFinset
  have portOut (x : Nat) (h : x ∈ ports q.1.1 xs) : x ∈ outside :=
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (ports_old h),
      fun hi => (CoverPlateau.mem_ports.mp h).1 (List.mem_toFinset.mp hi)⟩
  have uOutside : u ∈ outside := portOut _ (by simp [boundary])
  have vOutside : v ∈ outside := portOut _ (by simp [boundary])
  have off {x : Nat} (h : x ∈ outside) : x ∉ labels s := fun hl =>
    (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (slots hl))
  obtain ⟨pick,within,hit,price⟩ := Gadget.gadget_witness (u := u) (v := v) (p := p) (o := ∅)
    valid (by simp) (off uOutside) (off vOutside) q.1.2
  simp only [Finset.empty_union] at hit
  have priceBoth : score (Gadget.store q.1.2 s p) pick = variablePrice p true true := by
    simpa using price
  have sub : (vertices (contract q xs u v s t).1.1).toFinset ⊆ outside ∪ pick := by
    intro x hx
    obtain ⟨e,he,side⟩ := vertices_iff.mp (List.mem_toFinset.mp hx)
    change e ∈ Pivot.drop q.1.1 xs ++ Gadget.edges u v s p at he
    rcases List.mem_append.mp he with keep | added
    · obtain ⟨raw,off₁,off₂⟩ := Pivot.drop_iff.mp keep
      have h : x ∈ vertices q.1.1 := vertices_iff.mpr ⟨e,raw,side⟩
      have notInside : x ∉ xs := side.elim (· ▸ off₁) (· ▸ off₂)
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h,
        fun h => notInside (List.mem_toFinset.mp h)⟩)
    · rcases gadget_endpoint added side with (rfl | rfl) | ⟨_,link⟩
      · exact Finset.mem_union_left _ uOutside
      · exact Finset.mem_union_left _ vOutside
      · have avoid (z : Nat) (h : z ∈ outside) : z ∉ pick :=
          fun hp => off h (List.mem_toFinset.mp (within hp))
        exact Finset.mem_union_right _ (link.elim (fun h => (hit _ h).resolve_left (avoid u uOutside))
          (fun h => (hit _ h).resolve_left (avoid v vOutside)))
  have apart : Disjoint outside pick := Finset.disjoint_left.mpr
    (fun _ a b => off a (List.mem_toFinset.mp (within b)))
  have retained : score (Gadget.store q.1.2 s p) outside = score q.1.2 outside := by
    apply Finset.sum_congr rfl
    intro x hx
    exact Gadget.read_outside (off hx) _ _
  have unionCost : score (Gadget.store q.1.2 s p) (outside ∪ pick) =
      score q.1.2 outside + score (Gadget.store q.1.2 s p) pick := by
    exact (Finset.sum_union apart).trans (congrArg (· + score (Gadget.store q.1.2 s p) pick) retained)
  have newBound : mass (contract q xs u v s t) ≤
      score (Gadget.store q.1.2 s p) (outside ∪ pick) := by
    rw [mass_eq_score]
    exact Finset.sum_le_sum_of_subset sub
  have oldSplit : score q.1.2 outside + score q.1.2 xs.toFinset = mass q := by
    rw [mass_eq_score]
    exact Finset.sum_sdiff (fun _ h => List.mem_toFinset.mpr (scope (List.mem_toFinset.mp h)))
  have identity : t.both = p.fixed + variablePrice p true true :=
    code_exact (profile_inequalities profile) true true
  have localBound := all_region profile
  change p.fixed + mass (contract q xs u v s t) ≤ mass q
  omega

theorem pieces_bounded {q : WeightedQuery} {xs : List Nat} {u v : Nat} {t : Prices}
    (scope : xs ⊆ vertices q.1.1) (profile : Profile q.1.1 q.1.2 xs u v t) :
    (code t).left ≤ mass q ∧ (code t).right ≤ mass q ∧ (code t).mixed ≤ mass q := by
  let p := code t
  have within : score q.1.2 xs.toFinset ≤ mass q := by
    rw [mass_eq_score]
    exact Finset.sum_le_sum_of_subset (fun _ h => List.mem_toFinset.mpr (scope (List.mem_toFinset.mp h)))
  have upper := (all_region profile).trans within
  have identity : t.both = p.fixed + variablePrice p true true :=
    code_exact (profile_inequalities profile) true true
  change p.left ≤ mass q ∧ p.right ≤ mass q ∧ p.mixed ≤ mass q
  cases style : p.series <;> simp [variablePrice,interaction,style] at identity <;> omega

abbrev State := Option WeightedQuery

def step (s : State) : State := s.bind reduce

def fuel (s : State) : Nat := s.elim 0 (fun q => (vertices q.1.1).length)

def run (q : WeightedQuery) : State := step^[(vertices q.1.1).length] (some q)

private theorem card_vertices (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
  List.toFinset_card_of_nodup (List.nodup_dedup _)

theorem step_exact (s : State) : LeafCredit.Holds (step s) ↔ LeafCredit.Holds s := by
  cases s with
  | none => rfl
  | some q => exact reduce_exact q

theorem step_progress {s : State} (changed : step s ≠ s) : fuel (step s) < fuel s := by
  cases s with
  | none => exact (changed rfl).elim
  | some q =>
    cases found : discover q with
    | none => exact (changed (by simp [step,reduce,found])).elim
    | some o =>
      cases next : reduce q with
      | none =>
        obtain ⟨⟨_,_,_,unique,size,_⟩,scope⟩ := discover_exact found
        have card := Finset.card_le_card (show o.1.1.toFinset ⊆ (vertices q.1.1).toFinset from
          fun _ h => List.mem_toFinset.mpr (scope (List.mem_toFinset.mp h)))
        rw [List.toFinset_card_of_nodup unique,card_vertices] at card
        simp [step,next,fuel]
        omega
      | some rest =>
        have decline := reduce_decreases found next
        simpa only [step,Option.bind_some,next,fuel,Option.elim_some,
          card_vertices] using decline

private theorem stable {s : State} {n : Nat} (enough : fuel s ≤ n) :
    step (step^[n] s) = step^[n] s := by
  induction n generalizing s with
  | zero =>
    change step s = s
    by_contra neq
    have lower := step_progress neq
    omega
  | succ n ih =>
    by_cases done : step s = s
    · have all (k : Nat) : step^[k] s = s := by
        induction k with
        | zero => rfl
        | succ j hj => simpa only [Function.iterate_succ_apply',hj] using done
      simpa only [all] using done
    · rw [Function.iterate_succ_apply]
      exact ih (by have := step_progress done; omega)

theorem run_fixed (q : WeightedQuery) : step (run q) = run q :=
  stable (show fuel (some q) ≤ (vertices q.1.1).length from Nat.le_refl _)

theorem run_exact (q : WeightedQuery) : LeafCredit.Holds (run q) ↔ weightedWithin q := by
  have maintains (n : Nat) (s : State) : LeafCredit.Holds (step^[n] s) ↔ LeafCredit.Holds s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact (step^[n] s)).trans ih
  exact maintains _ _

theorem run_exhausted {q rest : WeightedQuery} (success : run q = some rest) :
    discover rest = none := by
  have fixed := run_fixed q
  rw [success] at fixed
  change reduce rest = some rest at fixed
  cases h : discover rest with
  | none => rfl
  | some o => exact (Nat.lt_irrefl _ (reduce_decreases h fixed)).elim

abbrev ScanState := Bool × State

def tick (s : ScanState) : ScanState :=
  if s.1 then s else s.2.elim (true,none) (fun q =>
    (discover q).elim (true,some q) (fun o => (false,commit q o)))

theorem tick_stops {s : ScanState} (h : s.1 = true) : tick s = s := by simp [tick,h]

theorem tick_marks {s : ScanState} (kept : s.1 = true → step s.2 = s.2) :
    (tick s).1 = true → step (tick s).2 = (tick s).2 := by
  rcases s with ⟨flag,o⟩
  cases flag
  · cases o with
    | none => simp [tick,step]
    | some q => cases found : discover q <;> simp [tick,found,step,reduce]
  · exact kept

theorem tick_projection {s : ScanState} (kept : s.1 = true → step s.2 = s.2) :
    (tick s).2 = step s.2 := by
  rcases s with ⟨flag,o⟩
  cases flag
  · cases o with
    | none => rfl
    | some q => cases found : discover q <;> simp [tick,step,reduce,found]
  · exact (kept rfl).symm

def runEarly (q : WeightedQuery) : State :=
  (tick^[(vertices q.1.1).length] (false,some q)).2

theorem run_early_eq (q : WeightedQuery) : runEarly q = run q := by
  have projects (n : Nat) {s : ScanState} (kept : s.1 = true → step s.2 = s.2) :
      (tick^[n] s).2 = step^[n] s.2 := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      simpa only [Function.iterate_succ_apply,tick_projection kept] using ih (tick_marks kept)
  exact projects _ (s := (false,some q)) (by simp)

def solve (q : WeightedQuery) : Option Bool :=
  (runEarly q).elim (some false) PendantCredit.solve

theorem solve_exact {q : WeightedQuery} {b : Bool} (h : solve q = some b) :
    b = true ↔ weightedWithin q := by
  have preserved := run_exact q
  cases eq : run q with
  | none =>
    have no : ¬ weightedWithin q := by simpa [eq,LeafCredit.Holds] using preserved.mpr
    have same : false = b := by simpa [solve,run_early_eq,eq] using h
    subst b
    simp [no]
  | some rest =>
    have prior : PendantCredit.solve rest = some b := by simpa [solve,run_early_eq,eq] using h
    exact (PendantCredit.solve_exact prior).trans (by simpa [eq,LeafCredit.Holds] using preserved)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoPortPrices.Closure
