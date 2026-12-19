import ResidualTwoTerminalHardPhase

/-! The hard phase has a supplied region and its interior can be found in two rounds. -/
namespace CanonicalResidual.TwoTerminalHardPhase

open Cslib.Logic.PL

def interior (f : CNF Nat) : TwoTerminal.Names := TwoTerminal.flood 2 (build f) terminals 2

private theorem var_of_literal {f : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (present : r ∈ f) (lit : l ∈ r) : l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,present,l.2,lit⟩)

private theorem packet_mem_build {f : CNF Nat} {r q : Clause Nat} (hr : r ∈ f) (hq : q ∈ packet r) :
    q ∈ build f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hq⟩)

private theorem guard_active (f : CNF Nat) : 2 ∈ (build f).distinctVars :=
  var_of_literal (l := (2,false)) (show switchRow ∈ build f by simp [build]) (by simp [switchRow])

theorem terminals_active (f : CNF Nat) : 0 ∈ (build f).distinctVars ∧ 1 ∈ (build f).distinctVars := by
  have row : switchRow ∈ build f := by simp [build]
  exact ⟨var_of_literal (l := (0,true)) row (by simp [switchRow]),
    var_of_literal (l := (1,true)) row (by simp [switchRow])⟩

private theorem firstPacket_grow {f : CNF Nat} {first : Literal Nat} {tail : Clause Nat}
    (present : first :: tail ∈ f) {l : Literal Nat} (lit : l ∈ ([(2,true),moved first,(selector first,true)] : Clause Nat))
    (left : l.1 ≠ 0) (right : l.1 ≠ 1) : l.1 ∈ TwoTerminal.grow (build f) terminals [2] := by
  let row : Clause Nat := [(2,true),moved first,(selector first,true)]
  have original : row ∈ build f := packet_mem_build present (by simp [packet,row])
  have local_ : row ∈ TwoTerminal.localRows (build f) [2] := TwoTerminal.mem_local.mpr
    ⟨original,(2,true),by simp [row],by simp⟩
  exact TwoTerminal.mem_grow.mpr ⟨var_of_literal original lit,Or.inr ⟨⟨left,right⟩,var_of_literal local_ lit⟩⟩

theorem interior_exact (f : CNF Nat) (v : Nat) :
    v ∈ interior f ↔ v ∈ (build f).distinctVars ∧ v ≠ 0 ∧ v ≠ 1 := by
  have spec := TwoTerminal.flood_spec (k := 2) (border := terminals) (guard_active f) (by decide)
  constructor
  · intro h
    exact ⟨spec.2.1 h,spec.2.2.1 _ h⟩
  · rintro ⟨active,left,right⟩
    let first := TwoTerminal.grow (build f) terminals [2]
    have step1Active : first ⊆ (build f).distinctVars := TwoTerminal.grow_active _ _ _
    have keeps : first ⊆ interior f := TwoTerminal.grow_keeps step1Active
    have two : v = 2 → v ∈ interior f := fun eq => eq.symm ▸ spec.1
    obtain ⟨r,inF,sign,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp active)
    rcases List.mem_cons.mp inF with rfl | emitted
    · apply two
      exact (show v = 2 ∧ sign = false by simpa [switchRow,left,right] using lit).1
    · obtain ⟨q,hq,within⟩ := List.mem_flatMap.mp emitted
      cases q with
      | nil =>
        have eq : r = [(2,true)] := by simpa [packet] using within
        subst r
        apply two
        exact (show v = 2 ∧ sign = true by simpa using lit).1
      | cons source tail =>
        simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at within
        rcases within with rfl | rfl
        · exact keeps (firstPacket_grow hq lit left right)
        · have seen : selector source ∈ first := firstPacket_grow hq (l := (selector source,true))
            (by simp) (by unfold selector; split <;> omega) (by unfold selector; split <;> omega)
          have inLocal : (selector source,false) :: tail.map moved ∈ TwoTerminal.localRows (build f) first :=
            TwoTerminal.mem_local.mpr ⟨inF,(selector source,false),by simp,seen⟩
          change v ∈ TwoTerminal.grow (build f) terminals first
          exact TwoTerminal.mem_grow.mpr ⟨active,Or.inr ⟨⟨left,right⟩,var_of_literal inLocal lit⟩⟩

private theorem every_row_touched (f : CNF Nat) (r : Clause Nat) (hr : r ∈ build f) :
    ∃ l ∈ r, l.1 ∈ interior f := by
  have choose (l : Literal Nat) (lit : l ∈ r) (high : 1 < l.1) : ∃ m ∈ r, m.1 ∈ interior f :=
    ⟨l,lit,(interior_exact f l.1).mpr ⟨var_of_literal hr lit,by omega,by omega⟩⟩
  rcases List.mem_cons.mp hr with rfl | emitted
  · exact choose (2,false) (by simp [switchRow]) (by decide)
  · obtain ⟨q,_,present⟩ := List.mem_flatMap.mp emitted
    cases q with
    | nil =>
      have eq : r = [(2,true)] := by simpa [packet] using present
      subst r
      exact choose (2,true) (by simp) (by decide)
    | cons l tail =>
      simp only [packet,List.mem_cons,List.not_mem_nil,or_false] at present
      rcases present with rfl | rfl
      · exact choose (2,true) (by simp) (by decide)
      · exact choose (selector l,false) (by simp) (by unfold selector; split <;> omega)

theorem localRows_full (f : CNF Nat) : TwoTerminal.localRows (build f) (interior f) = build f := by
  apply List.filter_eq_self.mpr
  exact fun r hr => (TwoTerminal.touches_iff _ _).mpr (every_row_touched f r hr)

theorem allowed_interior (f : CNF Nat) : TwoTerminal.Allowed (build f) (interior f).length terminals (interior f) := by
  have spec := TwoTerminal.flood_spec (k := 2) (border := terminals) (guard_active f) (by decide)
  refine ⟨by decide,fun h => (spec.2.2.1 _ h).1 rfl,fun h => (spec.2.2.1 _ h).2 rfl,
    List.ne_nil_of_mem spec.1,spec.2.1,le_rfl,?_⟩
  intro r hr l hl
  have active := var_of_literal (TwoTerminal.mem_local.mp hr).1 hl
  by_cases left : l.1 = 0
  · exact Or.inr (Or.inl left)
  by_cases right : l.1 = 1
  · exact Or.inr (Or.inr right)
  exact Or.inl ((interior_exact f l.1).mpr ⟨active,left,right⟩)

theorem specification_sat (f : CNF Nat) (x y : Bool) :
    (TwoTerminal.specification (build f) terminals (interior f) x y).Satisfiable ↔
      (x || y) = true ∨ f.Satisfiable := by
  rw [← boundary_relation f x y]
  simp only [TwoTerminal.specification,localRows_full,terminals]
  constructor
  · rintro ⟨a,model⟩
    rw [CNF.eval_restrict,CNF.eval_restrict] at model
    exact ⟨Function.update (Function.update a 1 y) 0 x,by simp,by simp,model⟩
  · rintro ⟨a,hx,hy,model⟩
    refine ⟨a,?_⟩
    rw [CNF.eval_restrict,CNF.eval_restrict]
    simpa only [← hx,← hy,Function.update_eq_self] using model

end CanonicalResidual.TwoTerminalHardPhase

#print axioms CanonicalResidual.TwoTerminalHardPhase.interior_exact
#print axioms CanonicalResidual.TwoTerminalHardPhase.specification_sat
