import ResidualTwoTerminalEquality

/-! Boundary satisfiability factors over closed interiors at a fixed pair of ports. -/
namespace CanonicalResidual.TwoTerminal

open Cslib.Logic.PL

def PhasePossible (f : CNF Nat) (border : Ends) (inside : Names) (a b : Bool) : Prop :=
  ∃ σ : Nat → Bool, (localRows f inside).eval σ = true ∧ σ border.1 = a ∧ σ border.2 = b

theorem phasePossible_subset {f : CNF Nat} {border : Ends} {small large : Names} {a b : Bool}
    (sub : small ⊆ large) (possible : PhasePossible f border large a b) : PhasePossible f border small a b := by
  obtain ⟨σ,model,left,right⟩ := possible
  refine ⟨σ,(CNF.eval_eq_true_iff ..).mpr ?_,left,right⟩
  intro r hr
  obtain ⟨original,l,seen,hit⟩ := mem_local.mp hr
  exact (CNF.eval_eq_true_iff ..).mp model r (mem_local.mpr ⟨original,l,seen,sub hit⟩)

theorem closed_append {f : CNF Nat} {border : Ends} {first second : Names}
    (left : Closed f border first) (right : Closed f border second) : Closed f border (first ++ second) := by
  intro r hr l hl
  obtain ⟨old,p,hp,hit⟩ := mem_local.mp hr
  rcases List.mem_append.mp hit with one | two
  · exact (left r (mem_local.mpr ⟨old,p,hp,one⟩) l hl).imp (List.mem_append_left _) id
  · exact (right r (mem_local.mpr ⟨old,p,hp,two⟩) l hl).imp (List.mem_append_right _) id

theorem phasePossible_append {f : CNF Nat} {border : Ends} {first second : Names} {a b : Bool}
    (closed : Closed f border first) : PhasePossible f border (first ++ second) a b ↔
      PhasePossible f border first a b ∧ PhasePossible f border second a b := by
  constructor
  · exact fun both => ⟨phasePossible_subset (fun _ => List.mem_append_left _) both,
      phasePossible_subset (fun _ => List.mem_append_right _) both⟩
  · rintro ⟨⟨x,one,xLeft,xRight⟩,⟨y,two,yLeft,yRight⟩⟩
    let z (v : Nat) := if v ∈ first then x v else y v
    refine ⟨z,(CNF.eval_eq_true_iff ..).mpr ?_,by simp [z,xLeft,yLeft],by simp [z,xRight,yRight]⟩
    intro r hr
    obtain ⟨old,p,hp,hit⟩ := mem_local.mp hr
    by_cases touchesFirst : r ∈ localRows f first
    · have eval := (CNF.eval_eq_true_iff ..).mp one r touchesFirst
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp eval
      refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,?_⟩
      rcases closed r touchesFirst l hl with interior | port | port
      · simpa only [Literal.eval,z,ite_eq_left interior] using yes
      · simpa only [Literal.eval,port,z,xLeft,yLeft,ite_self] using yes
      · simpa only [Literal.eval,port,z,xRight,yRight,ite_self] using yes
    · have inSecond : r ∈ localRows f second := mem_local.mpr ⟨old,p,hp,
        (List.mem_append.mp hit).resolve_left (fun inside => touchesFirst (mem_local.mpr ⟨old,p,hp,inside⟩))⟩
      have eval := (CNF.eval_eq_true_iff ..).mp two r inSecond
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp eval
      have away : l.1 ∉ first := fun h => touchesFirst (mem_local.mpr ⟨old,l,hl,h⟩)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa only [Literal.eval,z,ite_eq_right away] using yes⟩

theorem phasePossible_flatMap {α : Type} {f : CNF Nat} {border : Ends} {a b : Bool}
    (different : border.1 ≠ border.2) (xs : List α) (block : α → Names)
    (closed : ∀ x ∈ xs, Closed f border (block x)) :
    PhasePossible f border (xs.flatMap block) a b ↔ ∀ x ∈ xs, PhasePossible f border (block x) a b := by
  induction xs with
  | nil =>
    simp only [List.flatMap_nil,List.not_mem_nil,false_implies,implies_true,iff_true]
    refine ⟨fun v => if v = border.1 then a else b,(CNF.eval_eq_true_iff ..).mpr ?_,by simp,by simp [different.symm]⟩
    intro r hr
    obtain ⟨_,_,_,hit⟩ := mem_local.mp hr
    exact (List.not_mem_nil hit).elim
  | cons x xs ih =>
    rw [List.flatMap_cons,phasePossible_append (closed x List.mem_cons_self),
      ih (fun y hy => closed y (List.mem_cons_of_mem _ hy))]
    exact ⟨fun h y hy => (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ h.1) (h.2 y),
      fun h => ⟨h x List.mem_cons_self,fun y hy => h y (List.mem_cons_of_mem _ hy)⟩⟩

theorem phasePossible_floods {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) (a b : Bool) : PhasePossible f border inside a b ↔
      ∀ seed ∈ inside, PhasePossible f border (flood k f border seed) a b := by
  have factors : PhasePossible f border (inside.flatMap (flood k f border)) a b ↔
      ∀ seed ∈ inside, PhasePossible f border (flood k f border seed) a b :=
    phasePossible_flatMap ok.1 inside _ (fun _ h => (flood_allowed ok h).2.2.2.2.2.2)
  have includeFloods : inside.flatMap (flood k f border) ⊆ inside := by
    intro v hv
    obtain ⟨seed,hs,present⟩ := List.mem_flatMap.mp hv
    exact flood_least ok.2.2.2.2.2.2 hs present
  have includeInterior : inside ⊆ inside.flatMap (flood k f border) := by
    intro seed hs
    have away : seed ≠ border.1 ∧ seed ≠ border.2 :=
      ⟨fun eq => ok.2.1 (eq ▸ hs),fun eq => ok.2.2.1 (eq ▸ hs)⟩
    exact List.mem_flatMap.mpr ⟨seed,hs,(flood_spec (k := k) (ok.2.2.2.2.1 hs) away).1⟩
  exact (Iff.intro (phasePossible_subset includeFloods) (phasePossible_subset includeInterior)).trans factors

theorem allowed_append {k : Nat} {f : CNF Nat} {border : Ends} {u v : Names}
    (one : Allowed f k border u) (two : Allowed f k border v) : Allowed f (k+k) border (u ++ v) := by
  refine ⟨one.1,?_,?_,?_,?_,?_,closed_append one.2.2.2.2.2.2 two.2.2.2.2.2.2⟩
  · exact fun h => (List.mem_append.mp h).elim one.2.1 two.2.1
  · exact fun h => (List.mem_append.mp h).elim one.2.2.1 two.2.2.1
  · simp [one.2.2.2.1]
  · exact fun _ h => (List.mem_append.mp h).elim (fun h => one.2.2.2.2.1 h) (fun h => two.2.2.2.2.1 h)
  · simpa only [List.length_append] using Nat.add_le_add one.2.2.2.2.2.1 two.2.2.2.2.2.1

theorem phasePossible_iff_scan_fails {k : Nat} {f : CNF Nat} {border : Ends} {inside : Names}
    (ok : Allowed f k border inside) (a b : Bool) :
    PhasePossible f border inside a b ↔ Probe.scan k (specification f border inside a b) = false :=
  (specification_with_ports (q := (border,inside)) ok.1 a b).symm.trans
    (scan_false_iff_sat (specification_small ok a b)).symm

end CanonicalResidual.TwoTerminal

#print axioms CanonicalResidual.TwoTerminal.phasePossible_append
#print axioms CanonicalResidual.TwoTerminal.phasePossible_floods
