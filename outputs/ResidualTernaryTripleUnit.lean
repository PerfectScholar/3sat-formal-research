import ResidualTernaryTripleChoice

/-! A minimal inconsistent triple of nonempty distinct-name clauses has a unit
whose propagation leaves two opposite units. -/
namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

open Cslib.Logic.PL
open BoundedInputResolution (opposite without)

set_option maxHeartbeats 1040000
set_option maxRecDepth 10000

def assign (x : Literal Nat) (a : Nat → Bool) : Nat → Bool := Function.update a x.1 x.2

def afterUnit (x : Literal Nat) (r : Clause Nat) : Option (Clause Nat) :=
  if r.contains x then none else some (without (opposite x) r)

private theorem opposite_twice (l : Literal Nat) : opposite (opposite l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem opposite_injective : Function.Injective opposite := by
  intro a b eq
  have back := congrArg opposite eq
  rwa [opposite_twice,opposite_twice] at back

theorem assigned_read (x : Literal Nat) (a : Nat → Bool) (r : Clause Nat) :
    r.eval (assign x a) = (afterUnit x r).elim true (fun c => c.eval a) := by
  by_cases present : x ∈ r
  · have yes : r.eval (assign x a) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨x,present,by simp [assign]⟩
    simpa [afterUnit,present] using yes
  have result : afterUnit x r = some (without (opposite x) r) := by simp [afterUnit,present]
  rw [result,Option.elim_some]
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,on⟩
    have other : l.1 ≠ x.1 := by
      intro same
      have read : x.2 = l.2 := by simpa [assign,same] using on
      exact present ((Prod.ext same read.symm : l = x) ▸ hl)
    have apart : l ≠ opposite x := by
      intro eq
      have names : l.1 = (opposite x).1 := congrArg (fun t : Literal Nat => t.1) eq
      exact other names
    exact ⟨l,List.mem_filter.mpr ⟨hl,bne_iff_ne.mpr apart⟩,by simpa [assign,other] using on⟩
  · rintro ⟨l,used,on⟩
    obtain ⟨hl,apart⟩ := List.mem_filter.mp used
    have other : l.1 ≠ x.1 := by
      intro same
      by_cases sameSign : l.2 = x.2
      · exact present ((Prod.ext same sameSign : l = x) ▸ hl)
      · have flipped : l.2 = !x.2 := by cases h : l.2 <;> cases k : x.2 <;> simp_all
        exact (bne_iff_ne.mp apart) (Prod.ext same flipped)
    exact ⟨l,hl,by simpa [assign,other] using on⟩

private theorem assigned_self {a : Nat → Bool} {x : Literal Nat} (on : a x.1 = x.2) :
    assign x a = a := by
  unfold assign
  rw [← on,Function.update_eq_self]

private theorem reading_unit (x : Literal Nat) (a : Nat → Bool) :
    Clause.eval a [x] = true ↔ a x.1 = x.2 := by
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem singleton_of_all {r : Clause Nat} (nd : r.Nodup) {x : Literal Nat}
    (used : x ∈ r) (all : ∀ l ∈ r, l = x) : r = [x] := by
  have sub : r ⊆ [x] := fun l hl => List.mem_singleton.mpr (all l hl)
  have len : 1 ≤ r.length := List.length_pos_iff.mpr (fun empty => by simp [empty] at used)
  exact List.perm_singleton.mp ((List.subperm_of_subset nd sub).perm_of_length_le len)

private theorem singleton_or_two {r : Clause Nat} (nd : (r.map Prod.fst).Nodup) (nonempty : r ≠ []) :
    (∃ x, r = [x]) ∨ TwoNames r := by
  classical
  by_cases two : TwoNames r
  · exact Or.inr two
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  refine .inl ⟨x,singleton_of_all (nd.of_map Prod.fst) hx ?_⟩
  intro l hl
  exact List.inj_on_of_nodup_map nd hl hx (Classical.byContradiction fun apart => two ⟨l,hl,x,hx,apart⟩)

private theorem two_inconsistent {r s : Clause Nat} (ndR : r.Nodup) (ndS : s.Nodup)
    (nonemptyR : r ≠ []) (nonemptyS : s ≠ [])
    (bad : ¬∃ a : Nat → Bool, r.eval a = true ∧ s.eval a = true) :
    ∃ x, r = [x] ∧ s = [opposite x] := by
  classical
  have clash {x y : Literal Nat} (hx : x ∈ r) (hy : y ∈ s) : y = opposite x := by
    by_contra away
    let a := assign x (assign y (fun _ => false))
    have on : a y.1 = y.2 := by
      by_cases name : y.1 = x.1
      · have val : y.2 = x.2 := by
          have diff : y.2 ≠ !x.2 := fun b => away (Prod.ext name b)
          cases hy : y.2 <;> cases hx : x.2 <;> simp_all
        simp [a,assign,name,val]
      · simp [a,assign,name]
    exact bad ⟨a,(Clause.eval_eq_true_iff ..).mpr ⟨x,hx,by simp [a,assign]⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨y,hy,on⟩⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonemptyR
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ nonemptyS
  have linked := clash hx hy
  exact ⟨x,singleton_of_all ndR hx (fun z hz => opposite_injective ((clash hz hy).symm.trans linked)),
    singleton_of_all ndS (linked ▸ hy) (fun _ hz => clash hx hz)⟩

abbrev PairOpen (r s : Clause Nat) : Prop := ∃ a : Nat → Bool, r.eval a = true ∧ s.eval a = true

def UnitPattern (r s t : Clause Nat) : Prop :=
  ∃ x y : Literal Nat, r = [x] ∧ afterUnit x s = some [y] ∧ afterUnit x t = some [opposite y]

private theorem unit_conflict_of_inconsistent {x : Literal Nat} {s t : Clause Nat}
    (ndS : s.Nodup) (ndT : t.Nodup)
    (openS : PairOpen [x] s) (openT : PairOpen [x] t)
    (bad : ¬∃ a : Nat → Bool, Clause.eval a [x] = true ∧ s.eval a = true ∧ t.eval a = true) :
    UnitPattern [x] s t := by
  obtain ⟨a,atXa,atS⟩ := openS
  obtain ⟨b,atXb,atT⟩ := openT
  have sameA := assigned_self ((reading_unit x a).mp atXa)
  have sameB := assigned_self ((reading_unit x b).mp atXb)
  cases left : afterUnit x s with
  | none =>
    have phase := assigned_read x b s
    rw [left,sameB,Option.elim_none] at phase
    exact (bad ⟨b,atXb,phase,atT⟩).elim
  | some s' =>
    cases right : afterUnit x t with
    | none =>
      have phase := assigned_read x a t
      rw [right,sameA,Option.elim_none] at phase
      exact (bad ⟨a,atXa,atS,phase⟩).elim
    | some t' =>
      have remains {r v : Clause Nat} (nd : r.Nodup) (phase : afterUnit x r = some v) : v.Nodup := by
        unfold afterUnit at phase
        split at phase
        · contradiction
        · cases phase
          exact nd.filter _
      have hasS : s' ≠ [] := by
        intro empty
        have phase := assigned_read x a s
        rw [left,sameA,Option.elim_some,atS,empty,Clause.eval_nil] at phase
        cases phase
      have hasT : t' ≠ [] := by
        intro empty
        have phase := assigned_read x b t
        rw [right,sameB,Option.elim_some,atT,empty,Clause.eval_nil] at phase
        cases phase
      have impossible : ¬ PairOpen s' t' := by
        rintro ⟨m,yesS,yesT⟩
        have readsS := assigned_read x m s
        have readsT := assigned_read x m t
        rw [left,Option.elim_some,yesS] at readsS
        rw [right,Option.elim_some,yesT] at readsT
        exact bad ⟨assign x m,(reading_unit ..).mpr (by simp [assign]),readsS,readsT⟩
      obtain ⟨y,eqS,eqT⟩ := two_inconsistent (remains ndS left) (remains ndT right) hasS hasT impossible
      exact ⟨x,y,rfl,eqS ▸ left,eqT ▸ right⟩

theorem unitPattern_unsat {r s t : Clause Nat} (found : UnitPattern r s t) :
    ¬∃ a : Nat → Bool, r.eval a = true ∧ s.eval a = true ∧ t.eval a = true := by
  rintro ⟨a,yesR,yesS,yesT⟩
  obtain ⟨x,y,rfl,hS,hT⟩ := found
  have fixed := assigned_self ((reading_unit x a).mp yesR)
  have readS := assigned_read x a s
  have readT := assigned_read x a t
  rw [fixed,yesS,hS,Option.elim_some] at readS
  rw [fixed,yesT,hT,Option.elim_some] at readT
  have z : y.2 = !y.2 := ((reading_unit y a).mp readS.symm).symm.trans
    ((reading_unit (opposite y) a).mp readT.symm)
  cases sign : y.2 <;> simp [sign] at z

theorem triple_unit_characterization {r s t : Clause Nat}
    (namesR : (r.map Prod.fst).Nodup) (namesS : (s.map Prod.fst).Nodup) (namesT : (t.map Prod.fst).Nodup)
    (openRS : PairOpen r s) (openST : PairOpen s t) (openTR : PairOpen t r) :
    (¬∃ a : Nat → Bool, r.eval a = true ∧ s.eval a = true ∧ t.eval a = true) ↔
      UnitPattern r s t ∨ UnitPattern s t r ∨ UnitPattern t r s := by
  constructor
  · intro bad
    obtain ⟨a,ha,hb⟩ := openRS
    obtain ⟨b,hbS,hc⟩ := openST
    have nr : r ≠ [] := fun h => by simp [h,Clause.eval_nil] at ha
    have ns : s ≠ [] := fun h => by simp [h,Clause.eval_nil] at hb
    have nt : t ≠ [] := fun h => by simp [h,Clause.eval_nil] at hc
    rcases singleton_or_two namesR nr with ⟨x,rfl⟩ | twoR
    · exact .inl (unit_conflict_of_inconsistent (namesS.of_map _) (namesT.of_map _) ⟨a,ha,hb⟩
        (by obtain ⟨a,h₁,h₂⟩ := openTR; exact ⟨a,h₂,h₁⟩) bad)
    rcases singleton_or_two namesS ns with ⟨y,rfl⟩ | twoS
    · exact .inr (.inl (unit_conflict_of_inconsistent (namesT.of_map _) (namesR.of_map _) ⟨b,hbS,hc⟩
        (by exact ⟨a,hb,ha⟩) (by rintro ⟨m,hs,ht,hr⟩; exact bad ⟨m,hr,hs,ht⟩)))
    rcases singleton_or_two namesT nt with ⟨z,rfl⟩ | twoT
    · exact .inr (.inr (unit_conflict_of_inconsistent (namesR.of_map _) (namesS.of_map _) openTR
        ⟨b,hc,hbS⟩
        (by rintro ⟨m,ht,hr,hs⟩; exact bad ⟨m,hr,hs,ht⟩)))
    · exact (bad (choose_three twoR twoS twoT)).elim
  · rintro (found | found | found) ⟨a,hr,hs,ht⟩
    · exact unitPattern_unsat found ⟨a,hr,hs,ht⟩
    · exact unitPattern_unsat found ⟨a,hs,ht,hr⟩
    · exact unitPattern_unsat found ⟨a,ht,hr,hs⟩

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples
