import ResidualPhaseRelativeBorderClauseRefutationRun
import ResidualConsequenceNAE

/-! Uniform-sign triples prevent every clause and literal test in the refutation front end. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation

open Cslib.Logic.PL Cslib.Complexity
open ConsequenceClosure (UniformTernary)
open PhaseSubclause (removeLiteral)

private theorem restriction_origin (pins : Clause Nat) (f : CNF Nat) (a : Nat → Bool)
    (agree : ∀ l∈pins, a l.1=l.2) {d : Clause Nat} (used : d∈f.restrictList pins) :
    ∃ r∈f, d.eval a=r.eval a ∧ ((∀ l∈r, l.1∉pins.map Prod.fst) → d=r) := by
  induction pins generalizing f with
  | nil => exact ⟨d,used,rfl,fun _ => rfl⟩
  | cons pin pins ih =>
    obtain ⟨v,b⟩ := pin
    rw [CNF.restrictList_cons] at used
    obtain ⟨mid,hm,evalMid,offMid⟩ := ih (f.restrict v b)
      (fun l hl => agree l (List.mem_cons_of_mem _ hl)) used
    obtain ⟨r,hr,avoids,rfl⟩ := CNF.mem_restrict.mp hm
    refine ⟨r,hr,evalMid.trans ?_,fun off => ?_⟩
    · have bit : a v=b := agree (v,b) List.mem_cons_self
      rw [Clause.eval_filter_ne_neg a avoids,Function.update_eq_self_iff.mpr bit.symm]
    · have unchanged : r.filter (· ≠ (v,!b)) = r := List.filter_eq_self.mpr fun l hl => by
        have diff : l.1 ≠ v := by
          intro same
          exact off l hl (by simp [same])
        have unequal : l ≠ (v,!b) := fun eq => diff (congrArg Prod.fst eq)
        exact decide_eq_true unequal
      rw [← unchanged]
      exact offMid fun l hl outside => off l (List.mem_filter.mp hl).1
        (List.mem_cons_of_mem _ outside)

private theorem refutes_false_without_pinned_violation {f : CNF Nat} (uniform : UniformTernary f)
    {pins : Clause Nat} {b : Bool} (same : ∀ l∈pins, l.2=b)
    (safe : ∀ r∈f, (∀ l∈r, l.1∈pins.map Prod.fst) → ∃ l∈r, l.2=b) :
    refutes f pins=false := by
  let names := pins.map Prod.fst
  let a (v : Nat) : Bool := if v∈names then b else !b
  have agree : ∀ l∈pins, a l.1=l.2 := fun l hl => by
    have inside : l.1∈names := List.mem_map_of_mem hl
    simp only [a,ite_eq_left inside,same l hl]
  let binary := HornHull.binaryPart (f.restrictList pins)
  have model : binary.eval a=true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro d hd
    have restricted : d∈f.restrictList pins := (List.mem_filter.mp hd).1
    have short := Obstruction.binary_width (f.restrictList pins) d hd
    obtain ⟨r,hr,eval,unchanged⟩ := restriction_origin pins f a agree restricted
    obtain ⟨wide,_,sign,uniformRow⟩ := uniform r hr
    have inPin : ∃ l∈r, l.1∈names := by
      by_contra untouched
      push Not at untouched
      have eq := unchanged untouched
      rw [eq,wide] at short
      omega
    rw [eval]
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases eq : sign=b
    · obtain ⟨l,hl,inside⟩ := inPin
      exact ⟨l,hl,by simp [a,inside,uniformRow l hl,eq]⟩
    · have offPin : ∃ l∈r, l.1∉names := by
        by_contra allPinned
        push Not at allPinned
        obtain ⟨l,hl,on⟩ := safe r hr allPinned
        exact eq ((uniformRow l hl).symm.trans on)
      obtain ⟨l,hl,outside⟩ := offPin
      have opposite : (!b)=sign := by cases sign <;> cases b <;> simp_all
      exact ⟨l,hl,by simp [a,outside,uniformRow l hl,opposite]⟩
  have yes : TwoSAT.solve binary=true := (TwoSAT.solve_eq_true_iff_mem _).mpr
    ⟨Obstruction.binary_width _,a,model⟩
  change (!TwoSAT.solve binary)=false
  rw [yes]
  rfl

theorem refutes_false_of_same_sign {f : CNF Nat} (uniform : UniformTernary f)
    {pins : Clause Nat} (few : pins.length≤2) {b : Bool} (same : ∀ l∈pins, l.2=b) :
    refutes f pins=false := by
  apply refutes_false_without_pinned_violation uniform same
  intro r hr allPinned
  obtain ⟨wide,distinct,_⟩ := uniform r hr
  have sub : (r.map Prod.fst).toFinset ⊆ (pins.map Prod.fst).toFinset := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact List.mem_toFinset.mpr (allPinned l hl)
  have three : (r.map Prod.fst).toFinset.card=3 := by
    rw [List.toFinset_card_of_nodup distinct,List.length_map,wide]
  have two : (pins.map Prod.fst).toFinset.card≤2 := (List.toFinset_card_le _).trans (by simpa using few)
  have count := Finset.card_le_card sub
  omega

private theorem has_empty_of_pinned_violation {b : Bool} {f : CNF Nat} {r : Clause Nat} (used : r∈f)
    {pins : Clause Nat} (same : ∀ l∈pins, l.2=b) (allPinned : ∀ l∈r, l.1∈pins.map Prod.fst)
    (opposite : ∀ l∈r, l.2≠b) : [] ∈ f.restrictList pins := by
  induction pins generalizing f r with
  | nil =>
    have eq : r=[] := List.eq_nil_iff_forall_not_mem.mpr (fun l hl => List.not_mem_nil (allPinned l hl))
    simpa only [CNF.restrictList_nil,eq] using used
  | cons p ps ih =>
    obtain ⟨v,bit⟩ := p
    have equals : bit=b := same (v,bit) List.mem_cons_self
    subst bit
    rw [CNF.restrictList_cons]
    have notTrue : (v,b)∉r := fun h => opposite (v,b) h rfl
    have kept : r.filter (· ≠ (v,!b)) ∈ f.restrict v b :=
      CNF.mem_restrict.mpr ⟨r,used,notTrue,rfl⟩
    apply ih kept (fun l hl => same l (List.mem_cons_of_mem _ hl))
    · intro l hl
      obtain ⟨old,passes⟩ := List.mem_filter.mp hl
      have h := allPinned l old
      rw [List.map_cons] at h
      rcases List.mem_cons.mp h with equal | tail
      · have sign : l.2=(!b) := by
          cases b
          · exact Bool.eq_true_of_not_eq_false (opposite l old)
          · exact Bool.eq_false_of_not_eq_true (opposite l old)
        have eq : l=(v,!b) := Prod.ext equal sign
        simp [eq] at passes
      · exact tail
    · exact fun l hl => opposite l (List.mem_filter.mp hl).1

theorem refutes_same_sign_iff {f : CNF Nat} (uniform : UniformTernary f)
    {pins : Clause Nat} {b : Bool} (same : ∀ l∈pins, l.2=b) :
    refutes f pins=true ↔ ∃ r∈f, (∀ l∈r, l.1∈pins.map Prod.fst) ∧ (∀ l∈r, l.2≠b) := by
  classical
  constructor
  · intro hit
    by_contra missing
    have safe : ∀ r∈f, (∀ l∈r, l.1∈pins.map Prod.fst) → ∃ l∈r, l.2=b := by
      intro r hr covered
      by_contra none
      exact missing ⟨r,hr,covered,fun l hl sign => none ⟨l,hl,sign⟩⟩
    rw [refutes_false_without_pinned_violation uniform same safe] at hit
    contradiction
  · rintro ⟨r,hr,allPinned,opposite⟩
    have empty : [] ∈ HornHull.binaryPart (f.restrictList pins) :=
      List.mem_filter.mpr ⟨has_empty_of_pinned_violation hr same allPinned opposite,rfl⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    have yes : TwoSAT.solve (HornHull.binaryPart (f.restrictList pins))=true := by
      simpa [refutes] using no
    obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff_mem _).mp yes
    have impossible := (CNF.eval_eq_true_iff ..).mp model [] empty
    contradiction

theorem uniform_forced_empty {f : CNF Nat} (uniform : UniformTernary f) : ForcedBatch.forced f=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  have no := refutes_false_of_same_sign uniform (pins := [Unate.flip l]) (by simp)
    (b := (Unate.flip l).2) (by simp)
  rw [refutes_single] at no
  have yes := (ForcedBatch.mem_forced.mp hl).2
  rw [no] at yes
  contradiction

private theorem uniform_local_ready {f : CNF Nat} (uniform : UniformTernary f) : Learn.Ready f := by
  intro r hr l hl
  apply Bool.eq_false_of_not_eq_true
  intro found
  obtain ⟨d,hd,sub⟩ := Learn.canDrop_iff.mp found
  obtain ⟨wr,_,rSign,sgnR⟩ := uniform r hr
  obtain ⟨wd,nodup,dSign,sgnD⟩ := uniform d hd
  have dList := List.Nodup.of_map Prod.fst nodup
  have flipSign : (Unate.flip l).2 = (!rSign) := by simp [Unate.flip,sgnR l hl]
  by_cases same : dSign=rSign
  · have contained : d ⊆ removeLiteral r l := by
      intro p hp
      rcases List.mem_cons.mp (sub hp) with eq | tail
      · have signs := (sgnD p hp).trans same
        rw [eq,flipSign] at signs
        cases rSign <;> contradiction
      · exact tail
    have length := dList.length_le_of_subset contained
    have bound := denied_width wr.le hl
    rw [List.length_map] at bound
    omega
  · have contained : d ⊆ [Unate.flip l] := by
      intro p hp
      rcases List.mem_cons.mp (sub hp) with eq | tail
      · exact List.mem_singleton.mpr eq
      · exact (same ((sgnD p hp).symm.trans (sgnR p (List.mem_filter.mp tail).1))).elim
    have length := dList.length_le_of_subset contained
    simp [wd] at length

theorem uniform_ready {f : CNF Nat} (uniform : UniformTernary f) : Ready f := by
  intro r hr l hl
  obtain ⟨width,_,b,sign⟩ := uniform r hr
  have no := uniform_local_ready uniform r hr l hl
  unfold canDrop
  simp only [no,Bool.false_eq_true,ite_false]
  apply refutes_false_of_same_sign uniform (denied_width width.le hl) (b := !b)
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  simp [Unate.flip,sign p (List.mem_filter.mp hp).1]

theorem uniform_binary_empty {f : CNF Nat} (uniform : UniformTernary f) : HornHull.binaryPart f=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  have wide := (uniform d (List.mem_filter.mp hd).1).1
  have short := Obstruction.binary_width f d hd
  omega

theorem uniform_clean_fixed {f : CNF Nat} (uniform : UniformTernary f) : GuardObstruction.clean f=f := by
  have kept : Obstruction.strip f=f := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨_,_,b,sign⟩ := uniform r hr
    apply (Unate.consistent_spec r).mpr
    intro l hl flip
    have impossible := sign (Unate.flip l) flip
    simp [Unate.flip,sign l hl] at impossible
  rw [GuardObstruction.clean,kept]
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨_,_,b,sign⟩ := uniform r hr
  let a : Nat → Bool := fun _ => !b
  have no : r.eval a=false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
    simp [a,sign l hl] at on
  have relaxed : (HornHull.binaryPart f).eval a=true := by rw [uniform_binary_empty uniform]; rfl
  exact (List.mem_filter.mp (Obstruction.absorb_keeps hr relaxed no)).2

theorem uniform_front_fixed {f : CNF Nat} (uniform : UniformTernary f) :
    sweep f=f ∧ ForcedBatch.restrict f=f ∧ Learn.step f=f := by
  exact ⟨(sweep_fixed_iff _).mpr (uniform_ready uniform),
    by simp [ForcedBatch.restrict,uniform_forced_empty uniform],
    (Learn.step_fixed_iff _).mpr ⟨uniform_local_ready uniform,uniform_clean_fixed uniform⟩⟩

theorem uniform_step_eq_search {f : CNF Nat} (uniform : UniformTernary f) : step f=Search.step f := by
  obtain ⟨first,second,third⟩ := uniform_front_fixed uniform
  simp only [step,first,ForcedBatch.step,second,Learn.jointStep,third]

end CanonicalResidual.ProjectionWidth.RelativeBorder.ClauseRefutation
