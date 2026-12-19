import ResidualSignedChoiceHallPairDeficit

/-! An optional slot can couple many menus, but only one allocation can use it. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OptionalSeparator

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]

def eraseSlot (opts : I → Bool → Finset K) (slot : K) (i : I) (b : Bool) : Finset K :=
  (opts i b).erase slot

def ifOwned (required : Finset K) (opts : I → Bool → Finset K) (slot : K) (i : I) (b : Bool) : Prop :=
  slot ∈ opts i b ∧ Feasible (required \ opts i b) (fun (j : {v // v ≠ i}) => eraseSlot opts slot j.val)

theorem branch_exact {required : Finset K} {opts : I → Bool → Finset K} {slot : K}
    (optional : slot ∉ required) : Feasible required opts ↔
      Feasible required (eraseSlot opts slot) ∨ ∃ i b, ifOwned required opts slot i b := by
  classical
  constructor
  · rintro ⟨sgn,pick,unique,valid,covers⟩
    by_cases used : ∃ i, pick i = slot
    · obtain ⟨i,owner⟩ := used
      refine Or.inr ⟨i,sgn i,owner ▸ valid i,fun j => sgn j.val,fun j => pick j.val,
        fun j k same => Subtype.ext (unique same),fun j => ?_,fun k needed => ?_⟩
      · exact Finset.mem_erase.mpr ⟨fun same => j.property (unique (same.trans owner.symm)),valid j.val⟩
      · obtain ⟨inR,uncovered⟩ := Finset.mem_sdiff.mp needed
        obtain ⟨j,hit⟩ := covers k inR
        have other : j ≠ i := fun eq => uncovered (eq ▸ hit)
        exact ⟨⟨j,other⟩,Finset.mem_erase.mpr ⟨fun eq => optional (eq ▸ inR),hit⟩⟩
    · exact Or.inl ⟨sgn,pick,unique,fun i => Finset.mem_erase.mpr ⟨fun eq => used ⟨i,eq⟩,valid i⟩,
        fun k needed => let ⟨i,hit⟩ := covers k needed
          ⟨i,Finset.mem_erase.mpr ⟨fun eq => optional (eq ▸ needed),hit⟩⟩⟩
  · rintro (⟨sgn,pick,unique,valid,covers⟩ | ⟨i,b,use,sgn,pick,unique,valid,covers⟩)
    · exact ⟨sgn,pick,unique,fun i => Finset.mem_of_mem_erase (valid i),fun k needed =>
        let ⟨i,hit⟩ := covers k needed; ⟨i,Finset.mem_of_mem_erase hit⟩⟩
    · let signs (j : I) := if h : j = i then b else sgn ⟨j,h⟩
      let picks (j : I) := if h : j = i then slot else pick ⟨j,h⟩
      refine ⟨signs,picks,?_,fun j => ?_,fun k needed => ?_⟩
      · intro j l same
        by_cases one : j = i <;> by_cases two : l = i
        · exact one.trans two.symm
        · have eq : slot = pick ⟨l,two⟩ := by simpa only [picks,dite_eq_left one,dite_eq_right two] using same
          exact ((Finset.mem_erase.mp (valid ⟨l,two⟩)).1 eq.symm).elim
        · have eq : pick ⟨j,one⟩ = slot := by simpa only [picks,dite_eq_right one,dite_eq_left two] using same
          exact ((Finset.mem_erase.mp (valid ⟨j,one⟩)).1 eq).elim
        · have eq : pick ⟨j,one⟩ = pick ⟨l,two⟩ := by simpa only [picks,dite_eq_right one,dite_eq_right two] using same
          exact congrArg (fun v : {v // v ≠ i} => v.val) (unique eq)
      · by_cases own : j = i
        · subst j
          simpa [signs,picks] using use
        · simpa [signs,picks,own] using Finset.mem_of_mem_erase (valid ⟨j,own⟩)
      · by_cases ownerCovers : k ∈ opts i b
        · exact ⟨i,by simpa [signs] using ownerCovers⟩
        · obtain ⟨j,hit⟩ := covers k (Finset.mem_sdiff.mpr ⟨needed,ownerCovers⟩)
          exact ⟨j.val,by simpa [signs,j.property] using Finset.mem_of_mem_erase hit⟩

def owners (opts : I → Bool → Finset K) (slot : K) : Finset (I × Bool) :=
  Finset.univ.filter (fun p => slot ∈ opts p.1 p.2)

omit [DecidableEq I] in
theorem owner_count (opts : I → Bool → Finset K) (slot : K) :
    (owners opts slot).card ≤ 2 * Fintype.card I := by
  calc
    _ ≤ (Finset.univ : Finset (I × Bool)).card := Finset.card_filter_le _ _
    _ = 2 * Fintype.card I := by simp [Fintype.card_prod,Nat.mul_comm]

omit [Fintype I] [DecidableEq I] in
theorem owner_removes_at_most_one {required : Finset K} {opts : I → Bool → Finset K}
    {slot : K} {i : I} {b : Bool} (optional : slot ∉ required) (offered : slot ∈ opts i b)
    (short : (opts i b).card ≤ 2) : (required ∩ opts i b).card ≤ 1 := by
  have cover : required ∩ opts i b ⊆ (opts i b).erase slot := by
    intro k useful
    obtain ⟨need,atMenu⟩ := Finset.mem_inter.mp useful
    exact Finset.mem_erase.mpr ⟨fun eq => optional (eq ▸ need),atMenu⟩
  exact (Finset.card_le_card cover).trans (by rw [Finset.card_erase_of_mem offered]; omega)

theorem owner_deficit_drop {required : Finset K} {opts : I → Bool → Finset K}
    {slot : K} {i : I} {b : Bool} (optional : slot ∉ required) (offered : slot ∈ opts i b)
    (short : (opts i b).card ≤ 2)
    (enough : (required \ opts i b).card ≤ 2 * Fintype.card {j : I // j ≠ i}) :
    1 + (2 * Fintype.card {j : I // j ≠ i} - (required \ opts i b).card) ≤ 2 * Fintype.card I - required.card := by
  classical
  have cut := Finset.card_sdiff_add_card_inter required (opts i b)
  have paid := owner_removes_at_most_one optional offered short
  have vars : Fintype.card {j : I // j ≠ i} + 1 = Fintype.card I := by
    have source : Fintype.card {j : I // j ∈ ({i} : Finset I)} = 1 := by simp
    have total := Fintype.card_subtype_compl (p := fun j : I => j ∈ ({i} : Finset I))
    have size : Fintype.card {j : I // j ≠ i} = Fintype.card {j : I // j ∉ ({i} : Finset I)} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquiv (Equiv.refl I) (by simp)
    have nonzero := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    rw [size,total,source]
    omega
  omega

private def shared : Bool → Bool → Finset Nat := fun _ _ => {0,2}

theorem optional_needed_for_injection :
    Feasible ({0} : Finset Nat) shared ∧ ¬ Feasible ({0} : Finset Nat) (eraseSlot shared 2) := by
  constructor
  · refine ⟨fun _ => false,fun i => if i then 2 else 0,?_,?_,?_⟩
    · intro i j same
      cases i <;> cases j <;> simp_all
    · intro i
      cases i <;> simp [shared]
    · intro k need
      have eq := Finset.mem_singleton.mp need
      exact ⟨false,by simp [shared,eq]⟩
  · rintro ⟨sgn,pick,inj,valid,_⟩
    have onlyZero (i : Bool) : pick i = 0 := by
      have v := valid i
      simp only [eraseSlot,shared,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at v
      exact v.2.resolve_right v.1
    exact Bool.noConfusion (inj ((onlyZero false).trans (onlyZero true).symm))

private def incompatible : Unit → Bool → Finset Nat := fun _ b => if b then {2} else {0,1}

theorem optional_owner_cannot_cover :
    Feasible ({0,1} : Finset Nat) (eraseSlot incompatible 2) ∧
      ¬ ∃ i b, ifOwned ({0,1} : Finset Nat) incompatible 2 i b := by
  constructor
  · refine ⟨fun _ => false,fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,fun _ => ?_,fun k need => ?_⟩
    · simp [eraseSlot,incompatible]
    · exact ⟨(),by simpa [eraseSlot,incompatible] using need⟩
  · rintro ⟨⟨⟩,b,legally,_,_,_,_,covered⟩
    cases b
    · simp [incompatible] at legally
    · obtain ⟨i,_⟩ := covered 0 (by simp [incompatible])
      exact (i.property (Subsingleton.elim _ _)).elim

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OptionalSeparator
