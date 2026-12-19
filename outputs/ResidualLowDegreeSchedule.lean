import ResidualLowDegreeProjection

namespace CanonicalResidual.LowDegreeProjection

open Cslib.Logic.PL Finset DistinctSupports
open TwoTerminal (mem_outside outsideRows)
open SingletonScope (neighbors neighbors_mem low Criterion)

private theorem neighbors_nodup (f : CNF Nat) (v : Nat) : (neighbors f v).Nodup :=
  (CNF.nodup_distinctVars _).filter _

theorem degree_nonincrease {f : CNF Nat} {v w : Nat} (small : low f v = true) :
    (neighbors (eliminate (f,v)) w).length ≤ (neighbors f w).length := by
  have newNeighbor {x : Nat} (hx : x ∈ neighbors (eliminate (f,v)) w) :
      (x ∈ neighbors f w ∧ x ≠ v) ∨ (w ∈ neighbors f v ∧ x ∈ neighbors f v ∧ x ≠ w) := by
    obtain ⟨apart,r,hr,wIn,xIn⟩ := neighbors_mem.mp hx
    obtain ⟨l,hl,el⟩ := support_mem.mp wIn
    obtain ⟨m,hm,em⟩ := support_mem.mp xIn
    rcases List.mem_append.mp hr with outside | emitted
    · obtain ⟨present,off⟩ := mem_outside.mp outside
      exact .inl ⟨neighbors_mem.mpr ⟨apart,r,present,wIn,xIn⟩,fun h =>
        off m hm (List.mem_singleton.mpr (em.trans h))⟩
    · exact .inr ⟨el ▸ (summary_row emitted).2 l hl,em ▸ (summary_row emitted).2 m hm,apart⟩
  by_cases old : w ∈ neighbors f v
  · have swap : v ∈ neighbors f w := by
      obtain ⟨apart,r,hr,vIn,wIn⟩ := neighbors_mem.mp old
      exact neighbors_mem.mpr ⟨apart.symm,r,hr,wIn,vIn⟩
    let retained := ((neighbors f w).toFinset).erase v
    let added := ((neighbors f v).toFinset).erase w
    have subset : (neighbors (eliminate (f,v)) w).toFinset ⊆ retained ∪ added := by
      intro x hx
      rcases newNeighbor (List.mem_toFinset.mp hx) with ⟨keep,off⟩ | ⟨_,on,off⟩
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨off,List.mem_toFinset.mpr keep⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨off,List.mem_toFinset.mpr on⟩)
    have bound := (Finset.card_le_card subset).trans (Finset.card_union_le retained added)
    have keep : retained.card = (neighbors f w).length - 1 := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr swap),
        List.toFinset_card_of_nodup (neighbors_nodup f w)]
    have extra : added.card = (neighbors f v).length - 1 := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr old),
        List.toFinset_card_of_nodup (neighbors_nodup f v)]
    rw [List.toFinset_card_of_nodup (neighbors_nodup _ _),keep,extra] at bound
    have count : (neighbors f v).length ≤ 2 := of_decide_eq_true small
    have pos := List.length_pos_of_mem swap
    omega
  · exact (neighbors_nodup _ _).length_le_of_subset fun _ hx =>
      ((newNeighbor hx).resolve_right (fun h => old h.1)).1

def pick (f : CNF Nat) : Option Nat := f.distinctVars.find? (low f)

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => eliminate (f,v))

def prepare (f : CNF Nat) : CNF Nat := (step)^[f.distinctVars.length] f

theorem picked {f : CNF Nat} {v : Nat} (found : pick f = some v) :
    v ∈ f.distinctVars ∧ low f v = true :=
  ⟨List.mem_of_find?_eq_some found,List.find?_some (p := low f) found⟩

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases found : pick f with
  | none => simp [step,found]
  | some v => simpa [step,found] using eliminate_sat (picked found).2

theorem step_vars (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  cases found : pick f with
  | none => simpa [step,found] using hv
  | some w => exact (eliminate_vars (f,w) v (by simpa [step,found] using hv)).1

theorem step_decreases {f : CNF Nat} {v : Nat} (found : pick f = some v) :
    (step f).numVars < f.numVars := by
  have sub : (step f).distinctVars.toFinset ⊆ f.distinctVars.toFinset :=
    fun _ h => List.mem_toFinset.mpr (step_vars f (List.mem_toFinset.mp h))
  have live := List.mem_toFinset.mpr (picked found).1
  have absent : v ∉ (step f).distinctVars.toFinset := by
    intro hv
    exact (eliminate_vars (f,v) v (by simpa [step,found] using List.mem_toFinset.mp hv)).2 rfl
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => absent (eq.symm ▸ live)⟩)
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] using strict

theorem step_degree (f : CNF Nat) (v : Nat) :
    (neighbors (step f) v).length ≤ (neighbors f v).length := by
  cases found : pick f with
  | none => simp [step,found]
  | some w => simpa [step,found] using degree_nonincrease (w := v) (picked found).2

theorem step_wide {f : CNF Nat} {r : Clause Nat} (hr : r ∈ step f) (wide : 2 < r.length) : r ∈ f := by
  cases found : pick f with
  | none => simpa [step,found] using hr
  | some w =>
    have used : r ∈ eliminate (f,w) := by simpa [step,found] using hr
    rcases List.mem_append.mp used with outside | written
    · exact (mem_outside.mp outside).1
    · exact (not_le_of_gt wide (summary_row written).1).elim

private theorem iterate_sat (n : Nat) (f : CNF Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (step f)).trans (step_sat f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := iterate_sat ..

theorem step_length (f : CNF Nat) : (step f).length ≤ f.length + 4 := by
  cases found : pick f with
  | none => simp [step,found]
  | some v =>
    have retained : (outsideRows f [v]).length ≤ f.length := List.length_filter_le ..
    simpa only [step,found,Option.elim_some,eliminate,List.length_append] using
      Nat.add_le_add retained (summary_count (f,v))

theorem prepare_length (f : CNF Nat) : (prepare f).length ≤ f.length + 4 * f.numVars := by
  have bound (i : Nat) : (step^[i] f).length ≤ f.length + 4 * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have next := (step_length (step^[i] f)).trans (Nat.add_le_add_right ih 4)
      simpa only [Nat.mul_succ,Nat.add_assoc] using next
  exact (CNF.length_distinctVars f) ▸ bound f.distinctVars.length

private theorem iterate_stays (n : Nat) (f : CNF Nat) (stop : pick f = none) :
    step^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,step,stop]; rfl

private theorem fixed_after (n : Nat) (f : CNF Nat) (enough : f.numVars ≤ n) :
    pick (step^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    cases found : pick f with
    | none => exact found
    | some v => have less := step_decreases found; omega
  | succ n ih =>
    cases found : pick f with
    | none => rwa [iterate_stays _ _ found]
    | some v =>
      have less := step_decreases found
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem prepare_fixed (f : CNF Nat) : pick (prepare f) = none :=
  fixed_after _ _ (by rw [CNF.length_distinctVars])

private theorem iterate_degree (n : Nat) (f : CNF Nat) (v : Nat) :
    (neighbors (step^[n] f) v).length ≤ (neighbors f v).length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_degree _ _).trans ih

private theorem iterate_wide (n : Nat) (f : CNF Nat) {r : Clause Nat}
    (wide : 2 < r.length) : r ∈ step^[n] f → r ∈ f := by
  induction n with
  | zero => exact fun h => h
  | succ n ih => rw [Function.iterate_succ_apply']; exact fun h => ih (step_wide h wide)

theorem prepares_criterion {f : CNF Nat} (covers : Criterion f) :
    ∀ r ∈ prepare f, r.length ≤ 2 := by
  intro r kept
  by_contra! wide
  obtain ⟨v,inRow,wasSmall⟩ := covers r (iterate_wide _ f wide kept) wide
  obtain ⟨⟨x,b⟩,hl,eq⟩ := support_mem.mp inRow
  change x = v at eq
  subst x
  have live : v ∈ (prepare f).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,kept,b,hl⟩)
  have size : (neighbors f v).length ≤ 2 := of_decide_eq_true wasSmall
  have stillSmall : low (prepare f) v = true :=
    decide_eq_true ((iterate_degree _ f v).trans size)
  exact ((List.find?_eq_none.mp (prepare_fixed f) v live) stillSmall).elim

end CanonicalResidual.LowDegreeProjection
