import ResidualScopeGuardStarConsequencesNative
import ResidualHornPairLinearBarrier

/-! Linear exact-three formulas admit every two-name assignment in each star. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearBarrier

open Cslib.Logic.PL Cslib.Complexity
open DistinctSupports (support support_mem support_triple)
open HornPair (LinearThree)
open Discovered (base pending star)

def Taut (r : Clause Nat) : Prop := ∀ a : Nat → Bool, r.eval a = true

private theorem star_rows {f : CNF Nat} {v : Nat} {r : Clause Nat} (used : r ∈ star f v) :
    r ∈ f ∧ v ∈ support r := by
  obtain ⟨prior,touch⟩ := List.mem_filter.mp used
  exact ⟨(List.mem_filter.mp prior).1,support_mem.mpr ((CommonPivot.touches_iff v r).mp touch)⟩

theorem star_shared {f : CNF Nat} (shape : LinearThree f) {v : Nat} {r s : Clause Nat}
    (left : r ∈ star f v) (right : s ∈ star f v) (apart : r ≠ s)
    {w : Nat} (hr : w ∈ support r) (hs : w ∈ support s) : w = v := by
  by_contra diff
  have cap := shape.2 r (star_rows left).1 s (star_rows right).1 apart
  have subset : ({w,v} : Finset Nat) ⊆ support r ∩ support s := by
    intro u used
    simp only [Finset.mem_insert,Finset.mem_singleton] at used
    rcases used with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hr,hs⟩
    · exact Finset.mem_inter.mpr ⟨(star_rows left).2,(star_rows right).2⟩
  have two := Finset.card_le_card subset
  rw [Finset.card_pair diff] at two
  omega

private theorem one_full_row {f : CNF Nat} (shape : LinearThree f) (v : Nat)
    (pins : Finset Nat) (few : pins.card ≤ 2) {r s : Clause Nat}
    (left : r ∈ star f v) (right : s ∈ star f v)
    (rFull : support r ⊆ insert v pins) (sFull : support s ⊆ insert v pins) : r = s := by
  have cap : (insert v pins).card ≤ 3 := by
    have bound := Finset.card_insert_le v pins
    omega
  have eqR := Finset.eq_of_subset_of_card_le rFull (cap.trans_eq (shape.1 r (star_rows left).1).2.symm)
  have eqS := Finset.eq_of_subset_of_card_le sFull (cap.trans_eq (shape.1 s (star_rows right).1).2.symm)
  by_contra diff
  have meet := shape.2 r (star_rows left).1 s (star_rows right).1 diff
  rw [eqR,eqS,Finset.inter_self] at meet
  have three : (insert v pins).card = 3 := by rw [← eqR,(shape.1 r (star_rows left).1).2]
  omega

theorem extends_star {f : CNF Nat} (shape : LinearThree f) (v : Nat)
    (pins : Finset Nat) (few : pins.card ≤ 2) (pivotFree : v ∉ pins) (a : Nat → Bool) :
    ∃ b : Nat → Bool, (star f v).eval b = true ∧ ∀ w ∈ pins, b w = a w := by
  classical
  let scope := insert v pins
  have choice : ∃ bit : Bool, ∀ r ∈ star f v, support r ⊆ scope →
      r.eval (Function.update a v bit) = true := by
    by_cases someFull : ∃ r ∈ star f v, support r ⊆ scope
    · obtain ⟨r,used,full⟩ := someFull
      obtain ⟨l,entry,hit⟩ := support_mem.mp (star_rows used).2
      refine ⟨l.2,?_⟩
      intro s seen whole
      have same := one_full_row shape v pins few used seen full whole
      subst s
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,entry,by simp [hit]⟩
    · exact ⟨false,fun r used full => (someFull ⟨r,used,full⟩).elim⟩
  obtain ⟨bit,full⟩ := choice
  let seed := Function.update a v bit
  let fixed : CNF Nat := [(v,bit)] :: pins.toList.map (fun w => [(w,a w)])
  let net : Distributed.Network := (fixed,(star f v).map fun r => [r])
  have fixed_good : fixed.eval seed = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_cons.mp used with rfl | inPins
    · simp [seed,Clause.eval_cons,Literal.eval]
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inPins
      have no : w ≠ v := fun eq => pivotFree (eq ▸ Finset.mem_toList.mp hw)
      simp [seed,Clause.eval_cons,Literal.eval,Function.update_of_ne,no]
  have fixed_names : ∀ w, w ∈ fixed.vars ↔ w ∈ scope := by
    intro w
    constructor
    · intro name
      obtain ⟨r,used,b,entry⟩ := CNF.mem_vars.mp name
      rcases List.mem_cons.mp used with rfl | more
      · have eq := congrArg Prod.fst (List.mem_singleton.mp entry)
        exact Finset.mem_insert.mpr (Or.inl eq)
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp more
        have eq : w = u := congrArg Prod.fst (List.mem_singleton.mp entry)
        subst w
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_toList.mp hu))
    · intro member
      rcases Finset.mem_insert.mp member with rfl | seen
      · exact CNF.mem_vars.mpr ⟨_,List.mem_cons_self,bit,List.mem_singleton_self _⟩
      · exact CNF.mem_vars.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr seen)),
          a w,List.mem_singleton_self _⟩
  have covers : ∀ g ∈ net.2, GuardedCoreProjection.Projects g (Distributed.boundary net g) seed := by
    intro g seen
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp seen
    have boundaryWithin : Distributed.boundary net [r] ⊆ scope.toList := by
      intro w point
      obtain ⟨here,common | ⟨h,visible,diff,there⟩⟩ := Distributed.boundary_mem.mp point
      · exact Finset.mem_toList.mpr ((fixed_names w).mp common)
      · obtain ⟨s,other,rfl⟩ := List.mem_map.mp visible
        have apart : r ≠ s := fun eq => diff (by rw [eq])
        have onR : w ∈ support r := by
          obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp here
          rw [List.mem_singleton.mp hq] at hb
          exact support_mem.mpr ⟨(w,b),hb,rfl⟩
        have onS : w ∈ support s := by
          obtain ⟨q,hq,b,hb⟩ := CNF.mem_vars.mp there
          rw [List.mem_singleton.mp hq] at hb
          exact support_mem.mpr ⟨(w,b),hb,rfl⟩
        have pivot := star_shared shape used other apart onR onS
        exact Finset.mem_toList.mpr (Finset.mem_insert.mpr (Or.inl pivot))
    by_cases coversAll : support r ⊆ scope
    · exact ⟨seed,by simpa [CNF.eval_cons] using full r used coversAll,fun _ _ => rfl⟩
    · obtain ⟨w,own,off⟩ := Finset.not_subset.mp coversAll
      obtain ⟨l,entry,same⟩ := support_mem.mp own
      let updated := Function.update seed w l.2
      have model : r.eval updated = true :=
        (Clause.eval_eq_true_iff ..).mpr ⟨l,entry,by simp [updated,same]⟩
      refine ⟨updated,by simp [CNF.eval_cons,model],?_⟩
      intro u hu
      have ne : u ≠ w := by
        intro equal
        subst u
        exact off (Finset.mem_toList.mp (boundaryWithin hu))
      exact Function.update_of_ne ne l.2 seed
  obtain ⟨b,model,agrees⟩ := (Distributed.glue (p := net) seed).mp ⟨fixed_good,covers⟩
  refine ⟨b,?_,?_⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hit
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_right _
      (List.mem_flatten.mpr ⟨[r],List.mem_map_of_mem hit,List.mem_singleton_self _⟩))
  · intro w listed
    have present : w ∈ fixed.vars := (fixed_names w).mpr (Finset.mem_insert_of_mem listed)
    have no : w ≠ v := fun eq => pivotFree (eq ▸ listed)
    exact (agrees w (Or.inl present)).trans (Function.update_of_ne no bit a)

private theorem base_empty {f : CNF Nat} (shape : LinearThree f) : base f = [] :=
  List.filter_eq_nil_iff.mpr (fun r hr => by simp [LocalBinary.isBinary,(shape.1 r hr).1])

theorem rounds_taut {f : CNF Nat} (shape : LinearThree f) (n : Nat) :
    ∀ r ∈ rounds (setup f) n, Taut r := by
  induction n with
  | zero => exact fun _ absent => (List.not_mem_nil absent).elim
  | succ n ih =>
    intro r recorded
    have found := recorded
    unfold rounds at found
    rw [Function.iterate_succ_apply'] at found
    have small : ∀ r ∈ f, r.length ≤ 3 := fun r h => (shape.1 r h).1.le
    have scope := (rounds_sublist (setup f) n).subset
    obtain ⟨catalogued,old | ⟨v,_,noTouch,consequence⟩⟩ := (grow_mem small scope r).mp found
    · exact ih r old
    · intro a
      have pinsSmall : (support r).card ≤ 2 := by
        have size := (catalog_mem f r).mp catalogued
        exact (List.toFinset_card_le (r.map Prod.fst)).trans (by simpa using size.1)
      have away : v ∉ support r := fun touched => by
        have present := (CommonPivot.touches_iff v r).mpr (support_mem.mp touched)
        rw [noTouch] at present
        contradiction
      obtain ⟨b,yes,agrees⟩ := extends_star shape v (support r) pinsSmall away a
      have context : (base f ++ rounds (setup f) n : CNF Nat).eval b = true := by
        rw [base_empty shape,List.nil_append]
        exact (CNF.eval_eq_true_iff ..).mpr fun row used => ih row used b
      have row := consequence b context yes
      have equal : r.eval b = r.eval a := Clause.eval_congr fun l hl =>
        agrees l.1 (support_mem.mpr ⟨l,hl,rfl⟩)
      exact equal.symm.trans row

theorem closure_taut {f : CNF Nat} (shape : LinearThree f) :
    ∀ r ∈ closure f, Taut r := rounds_taut shape _

private theorem distinct_literals {r : Clause Nat} (length : r.length = 3) (size : (support r).card = 3) :
    ∃ x y z : Literal Nat, r = [x,y,z] ∧ x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
  obtain ⟨x,y,z,eq⟩ : ∃ x y z : Literal Nat, r = [x,y,z] := by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨k,tail⟩⟩⟩⟩ <;> simp at length
    exact ⟨x,y,z,rfl⟩
  subst r
  rw [support_triple] at size
  refine ⟨x,y,z,rfl,?_,?_,?_⟩
  · intro same
    rw [same,Finset.insert_idem] at size
    have := DistinctSupports.card_pair y.1 z.1
    omega
  · intro same
    have collapse : ({z.1,y.1,z.1} : Finset Nat) = {y.1,z.1} := by
      ext t
      simp [or_comm]
    rw [same,collapse] at size
    have := DistinctSupports.card_pair y.1 z.1
    omega
  · intro same
    rw [same] at size
    have bound : (({x.1,z.1} : Finset Nat)).card ≤ 2 := DistinctSupports.card_pair x.1 z.1
    have dedup : ({z.1,z.1} : Finset Nat) = {z.1} := by ext a; simp
    rw [dedup] at size
    omega

private theorem probe_taut {l : CNF Nat} (binary : LocalBinary.Binary l)
    (all : ∀ r ∈ l, Taut r) (x y z : Literal Nat)
    (xy : x.1 ≠ y.1) (xz : x.1 ≠ z.1) (yz : y.1 ≠ z.1) :
    LocalBinary.probe l x y z = true := by
  apply (LocalBinary.probe_iff binary x y z).mpr
  let a (v : Nat) := if v = x.1 then !x.2 else if v = y.1 then !y.2 else z.2
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r h => all r h a,?_,?_,?_⟩
  · cases b : x.2 <;> simp [a,Literal.eval,b]
  · cases b : y.2 <;> simp [a,Literal.eval,b,Ne.symm xy]
  · simp [a,Literal.eval,Ne.symm xz,Ne.symm yz]

theorem final_still_wide {f : CNF Nat} (shape : LinearThree f) :
    LocalBinary.saturate (f ++ closure f) = (closure f,f) := by
  let l := closure f
  have binary : LocalBinary.Binary l := fun r h =>
    ((catalog_mem f r).mp ((rounds_sublist (setup f) (catalog f).length).subset h)).1
  have start_eq : LocalBinary.start (f ++ l) = (l,f) := by
    have first : f.filter LocalBinary.isBinary = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by simp [LocalBinary.isBinary,(shape.1 r h).1])
    have second : f.filter (fun r => !LocalBinary.isBinary r) = f :=
      List.filter_eq_self.mpr (fun r h => by simp [LocalBinary.isBinary,(shape.1 r h).1])
    have third : l.filter LocalBinary.isBinary = l :=
      List.filter_eq_self.mpr (fun r h => by simp [LocalBinary.isBinary,binary r h])
    have fourth : l.filter (fun r => !LocalBinary.isBinary r) = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by simp [LocalBinary.isBinary,binary r h])
    simp only [LocalBinary.start,List.filter_append,first,second,third,fourth,List.nil_append,List.append_nil]
  have fixed : LocalBinary.Fixed (l,f) := by
    intro r h
    obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := distinct_literals (shape.1 r h).1 (shape.1 r h).2
    have taut := closure_taut shape
    simp [LocalBinary.tryRow,LocalBinary.shorten,
      probe_taut binary taut x y z xy xz yz,
      probe_taut binary taut x z y xz xy (Ne.symm yz),
      probe_taut binary taut y z x yz (Ne.symm xy) (Ne.symm xz)]
  change LocalBinary.sweep^[(f ++ l : CNF Nat).length + 1] (LocalBinary.start (f ++ l)) = (l,f)
  rw [start_eq,Function.iterate_fixed (LocalBinary.sweep_of_fixed fixed)]

theorem solve_declines {f : CNF Nat} (shape : LinearThree f) (nonempty : f ≠ []) :
    solve f = none := by
  have ready : widthCheck f = true := List.all_eq_true.mpr fun r h => decide_eq_true (shape.1 r h).1.le
  have width : LocalBinary.Binary (closure f) := fun r h =>
    ((catalog_mem f r).mp ((rounds_sublist (setup f) (catalog f).length).subset h)).1
  have sat : (closure f).Satisfiable :=
    ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr fun r h => closure_taut shape r h _⟩
  have frame : TwoSAT.solve (base f ++ closure f) = true := by
    rw [base_empty shape,List.nil_append]
    exact (TwoSAT.solve_eq_true_iff _).mpr ⟨width,sat⟩
  simp [solve,ready,finish,frame,LocalBinary.tryBinary,final_still_wide shape,LocalBinary.finishBinary,nonempty]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearBarrier
