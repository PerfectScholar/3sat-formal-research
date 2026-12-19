import ResidualColourPaletteBoundaryGateWitnessQuotient

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Scope Table Setup)
open WitnessSplit (Covered)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

def name (p : Literal Nat) : Nat := 2 * p.1 + if p.2 then 1 else 0

theorem name_injective : Function.Injective name := by
  intro ⟨p,s⟩ ⟨q,t⟩ h
  cases s <;> cases t
  · change 2 * p = 2 * q at h
    have same : p = q := by omega
    cases same
    rfl
  · change 2 * p = 2 * q + 1 at h
    omega
  · change 2 * p + 1 = 2 * q at h
    omega
  · change 2 * p + 1 = 2 * q + 1 at h
    have same : p = q := by omega
    cases same
    rfl

def offer (p : Literal Nat) : Literal Nat := (name p,true)

def forbid (p : Literal Nat × Literal Nat) : Clause Nat :=
  [(name p.1,false),(name p.2,false)]

def alphabet (f : CNF Nat) : Clause Nat := f.flatten.dedup

def blocked (q : (Table × Clause Nat) × Literal Nat) : CNF Nat :=
  (q.1.2.filter fun p => !Support.allowedPair q.1.1 q.2 p).map fun p => forbid (q.2,p)

def constraints (q : Table × Clause Nat) : CNF Nat :=
  q.2.flatMap fun p => blocked (q,p)

def formula (s : Scope) : CNF Nat :=
  (s.2.map (List.map offer)) ++ constraints (s.1,alphabet s.2)

def fits (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 2)

def decideLocal (s : Scope) : Option Bool :=
  if fits s.2 then some (!(GuardImplicationTable.build (formula s)).1)
  else WitnessSeparator.localAnswer s

theorem alphabet_mem {f : CNF Nat} {p : Literal Nat} : p ∈ alphabet f ↔ p ∈ f.flatten :=
  List.mem_dedup

private theorem forbid_mem {t : Table} {ls : Clause Nat} {p q : Literal Nat}
    (hp : p ∈ ls) (hq : q ∈ ls) (bad : Support.allowedPair t p q = false) :
    forbid (p,q) ∈ constraints (t,ls) :=
  List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem (List.mem_filter.mpr ⟨hq,by simp [bad]⟩)⟩

private theorem forbid_eval (a : Nat → Bool) (p q : Literal Nat) :
    (forbid (p,q)).eval a = true ↔ a (name p) = false ∨ a (name q) = false := by
  rw [Clause.eval_eq_true_iff]
  simp [forbid]

theorem formula_exact (s : Scope) : (formula s).Satisfiable ↔ Covered s.1 s.2 := by
  constructor
  · rintro ⟨a,model⟩
    let ps := (alphabet s.2).filter fun p => a (name p)
    have use (p : Literal Nat) : p ∈ ps ↔ p ∈ s.2.flatten ∧ a (name p) = true := by
      simp only [ps,List.mem_filter,alphabet_mem]
    refine ⟨ps,fun p hp => ((use p).mp hp).1,(Witness.clique_exact _).mpr ?_,?_⟩
    · intro p hp q hq
      obtain ⟨hp',ap⟩ := (use p).mp hp
      obtain ⟨hq',aq⟩ := (use q).mp hq
      cases bad : Support.allowedPair s.1 p q
      · have denied := forbid_mem (alphabet_mem.mpr hp') (alphabet_mem.mpr hq') bad
        have check := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_right _ denied)
        simpa [ap,aq] using (forbid_eval a p q).mp check
      · rfl
    · intro c hc
      have check := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_append_left _
        (List.mem_map_of_mem (f := List.map offer) hc))
      obtain ⟨p,hp,hit⟩ := (Clause.eval_eq_true_iff ..).mp check
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      exact ⟨r,hr,(use r).mpr ⟨List.mem_flatten.mpr ⟨c,hc,hr⟩,hit⟩⟩
  · rintro ⟨ps,_,clique,covers⟩
    let a (n : Nat) := ps.any fun p => name p == n
    have use (p : Literal Nat) : a (name p) = true ↔ p ∈ ps := by
      simp only [a,List.any_eq_true,beq_iff_eq]
      exact ⟨fun ⟨q,hq,same⟩ => name_injective same ▸ hq,fun hp => ⟨p,hp,rfl⟩⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with row | exclusion
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp row
      obtain ⟨p,hp,active⟩ := covers r hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨offer p,List.mem_map_of_mem hp,(use p).mpr active⟩
    · obtain ⟨p,_,part⟩ := List.mem_flatMap.mp exclusion
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp part
      have bad := (List.mem_filter.mp hq).2
      apply (forbid_eval a p q).mpr
      by_cases hp : p ∈ ps
      · right
        apply Bool.eq_false_iff.mpr
        intro on
        have ok := (Witness.clique_exact _).mp clique p hp q ((use q).mp on)
        simp [ok] at bad
      · exact Or.inl (Bool.eq_false_iff.mpr (fun on => hp ((use p).mp on)))

theorem formula_width {s : Scope} (checked : fits s.2 = true) :
    ∀ c ∈ formula s,c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp hc with row | exclusion
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp row
    rw [List.length_map]
    exact of_decide_eq_true (List.all_eq_true.mp checked _ hr)
  · obtain ⟨p,_,part⟩ := List.mem_flatMap.mp exclusion
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp part
    exact Nat.le_refl 2

theorem constraints_length (q : Table × Clause Nat) :
    (constraints q).length ≤ q.2.length * q.2.length := by
  have bound (ls : Clause Nat) :
      (ls.flatMap fun p => blocked (q,p)).length ≤ ls.length * q.2.length := by
    induction ls with
    | nil => simp
    | cons p ls ih =>
      have row : (blocked (q,p)).length ≤ q.2.length := by
        simp only [blocked,List.length_map]
        exact List.length_filter_le ..
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
        using Nat.add_le_add row ih
  exact bound q.2

theorem formula_length (s : Scope) :
    (formula s).length ≤ s.2.length + (alphabet s.2).length * (alphabet s.2).length := by
  simp only [formula,List.length_append,List.length_map]
  exact Nat.add_le_add_left (constraints_length (s.1,alphabet s.2)) _

theorem decide_local_complete {s : Scope} (checked : fits s.2 = true) :
    ∃ b, decideLocal s = some b ∧ (b = true ↔ Covered s.1 s.2) := by
  let conflict := (GuardImplicationTable.build (formula s)).1
  have exactness : conflict = true ↔ ¬ Covered s.1 s.2 :=
    (GuardImplicationTable.conflict_exact (formula_width checked)).trans (not_congr (formula_exact s))
  refine ⟨!conflict,by simp [decideLocal,checked,conflict],?_⟩
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr exactness).trans not_not

theorem decide_local_exact {s : Scope} {b : Bool} (hit : decideLocal s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  by_cases checked : fits s.2 = true
  · obtain ⟨c,hc,answer⟩ := decide_local_complete checked
    rw [hit] at hc
    cases hc
    exact answer
  · exact WitnessSeparator.local_answer_exact (by simpa only [decideLocal,ite_eq_right checked] using hit)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary
