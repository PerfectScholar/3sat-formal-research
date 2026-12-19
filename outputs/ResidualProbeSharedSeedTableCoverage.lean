import ResidualProbeSharedSeedTableWork
import ResidualProbeLinearSeedUnboundedCore

namespace CanonicalResidual.Probe.SharedSeedConsequences

open Cslib.Logic.PL

def scheduledPaths (f : CNF Nat) : CNF Nat := (SupportClosure.LinearSeeds.schedule f).flatMap SupportClosure.LinearSeeds.assignments

private theorem scheduled_marks {s : SupportClosure.Names} (size : s.length = 3) {p : Clause Nat}
    (used : p ∈ SupportClosure.LinearSeeds.assignments s) : p.map Prod.fst = s := by
  rcases s with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩ <;> simp at size
  subst rest
  simp only [SupportClosure.LinearSeeds.assignments,List.mem_flatMap,List.mem_map] at used
  obtain ⟨_,_,_,_,_,_,rfl⟩ := used
  rfl

theorem scheduled_eligible {f : CNF Nat} {p : Clause Nat} (used : p ∈ scheduledPaths f) :
    (p.map Prod.fst).Nodup ∧ p.toFinset.card ≤ 3 := by
  obtain ⟨s,hs,hp⟩ := List.mem_flatMap.mp used
  obtain ⟨len,unique⟩ := SupportClosure.LinearSeeds.schedule_shape hs
  have names := scheduled_marks len hp
  have sameLength := congrArg List.length names
  rw [List.length_map,len] at sameLength
  exact ⟨names.symm ▸ unique,(List.toFinset_card_le _).trans_eq sameLength⟩

def emit (paths : CNF Nat) (flags : List Bool) : CNF Nat :=
  (paths.zip flags).filterMap fun p => if p.2 then some (p.1.map opposite) else none

private theorem emit_map (paths : CNF Nat) (refutes : Clause Nat → Bool) :
    emit paths (paths.map refutes) = (paths.filter refutes).map (List.map opposite) := by
  induction paths with
  | nil => rfl
  | cons p rest ih =>
    cases h : refutes p <;> simp [emit,h] at ih ⊢ <;> exact ih

def learnWithTable (f : CNF Nat) : CNF Nat :=
  let paths := scheduledPaths f
  (emit paths (batch 3 f paths)).dedup

theorem learn_with_table_eq {f : CNF Nat} (unique : ∀ r ∈ f,r.Nodup) :
    learnWithTable f = SupportClosure.LinearSeeds.learn f := by
  change (emit (scheduledPaths f) (batch 3 f (scheduledPaths f))).dedup = _
  rw [batch_exact (paths := scheduledPaths f) unique (fun _ used => scheduled_eligible used),emit_map]
  unfold scheduledPaths SupportClosure.LinearSeeds.learn
  rw [List.filter_flatMap,List.map_flatMap]
  apply congrArg List.dedup
  apply List.flatMap_congr
  intro s used
  unfold SupportClosure.learned
  apply congrArg (List.map (List.map opposite))
  apply List.filter_congr
  intro p hp
  exact (SupportClosure.scan_focus_eq (f,s) p
    (SupportClosure.LinearSeeds.assignments_seeded (SupportClosure.LinearSeeds.schedule_shape used).1 p hp)).symm

def strengthenWithTable (f : CNF Nat) : CNF Nat :=
  f ++ (learnWithTable f).filter fun c => !f.any (fun r => WidthThreeProjection.subsumes (r,c))

theorem strengthen_with_table_eq {f : CNF Nat} (linear : HornPair.LinearThree f) :
    strengthenWithTable f = SupportClosure.LinearSeeds.strengthen f := by
  unfold strengthenWithTable SupportClosure.LinearSeeds.strengthen SupportClosure.LinearSeeds.fresh
  rw [learn_with_table_eq (HornPair.linear_unique linear)]

theorem strengthen_with_table_exact {f : CNF Nat} (linear : HornPair.LinearThree f) (a : Nat → Bool) :
    (strengthenWithTable f).eval a = f.eval a := by
  rw [strengthen_with_table_eq linear,SupportClosure.LinearSeeds.strengthens_exact]

theorem linear_conflict_label_size {f : CNF Nat} {vocab s : Support} (linear : HornPair.LinearThree f)
    (used : s ∈ conflicts 3 (compile 3 vocab f)) (distinct : (s.toList.map Prod.fst).Nodup) : s.card = 3 := by
  obtain ⟨limit,l,a,b,one,two,rfl⟩ := conflicts_iff.mp used
  have inLeft : a.toList ⊆ (a ∪ b).toList := fun _ h => Finset.mem_toList.mpr
    (Finset.mem_union_left _ (Finset.mem_toList.mp h))
  have inRight : b.toList ⊆ (a ∪ b).toList := fun _ h => Finset.mem_toList.mpr
    (Finset.mem_union_right _ (Finset.mem_toList.mp h))
  have clash : Clash f (a ∪ b).toList := .inr ⟨l,(compile_sound one).mono inLeft,(compile_sound two).mono inRight⟩
  have hit := clash_implies_scan (HornPair.linear_unique linear) distinct clash
  by_contra notThree
  have quiet {p : Clause Nat} (small : p.length ≤ 2) : Probe.scan 0 (f.restrictList p) = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    have path := Probe.scan_trace _ _ found
    cases p with
    | nil =>
      have bad := Probe.trace_scan 0 _ ((path.restrict 0 false).restrict 1 false)
      change Probe.scan 0 ((f.restrict 0 false).restrict 1 false) = true at bad
      rw [HornPair.scans_two_pins_false linear] at bad
      contradiction
    | cons x tail =>
      cases tail with
      | nil =>
        have bad := Probe.trace_scan 0 _ (path.restrict 0 false)
        change Probe.scan 0 ((f.restrict x.1 x.2).restrict 0 false) = true at bad
        rw [HornPair.scans_two_pins_false linear] at bad
        contradiction
      | cons y rest =>
        have empty : rest = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at small
          omega
        subst rest
        exact Bool.false_ne_true ((HornPair.scans_two_pins_false linear x.1 y.1 x.2 y.2).symm.trans found)
  have small : (a ∪ b).toList.length ≤ 2 := by rw [Finset.length_toList]; omega
  exact Bool.false_ne_true ((quiet small).symm.trans hit)

namespace Coverage

open SupportClosure.LinearSeeds.UnboundedCore (base terminal formula_linear pins base_refutes step_mem terminal_mem)

def otherPins : Clause Nat := [(0,true),(1,true),(3,true)]

private def threeOn (v : Nat) : Bool := decide (v = 0 ∨ v = 1 ∨ v = 3)

theorem other_pins_sat (n : Nat) : ((base n).restrictList otherPins).Satisfiable := by
  apply (CNF.satisfiable_restrictList_iff _ (assign := otherPins) (by decide)).mpr
  refine ⟨threeOn,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  · simp [otherPins,threeOn]
  · intro r hr
    unfold base SupportClosure.LinearSeeds.UnboundedCore.formula at hr
    rcases List.mem_append.mp hr with fromStep | last
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp fromStep
      have caseSplit : i = 0 ∨ threeOn i = false ∨ threeOn (i+1) = false := by
        by_contra no
        simp only [not_or] at no
        have x := Bool.eq_true_of_not_eq_false no.2.1
        have y := Bool.eq_true_of_not_eq_false no.2.2
        simp only [threeOn,decide_eq_true_eq] at x y
        omega
      apply (Clause.eval_eq_true_iff ..).mpr
      rcases caseSplit with rfl | hx | hy
      · exact ⟨(3,true),by simp [SupportClosure.LinearSeeds.UnboundedCore.step],by decide⟩
      · exact ⟨(i,false),by simp [SupportClosure.LinearSeeds.UnboundedCore.step],hx⟩
      · exact ⟨(i+1,false),by simp [SupportClosure.LinearSeeds.UnboundedCore.step],hy⟩
    · obtain rfl := List.mem_singleton.mp last
      apply (Clause.eval_eq_true_iff ..).mpr
      refine ⟨(n+5,false),by simp [terminal],?_⟩
      simp [threeOn]

theorem same_table_two_distinct_seeds (n : Nat) : batch 3 (base n) [pins,otherPins] = [true,false] := by
  have eligible : ∀ p ∈ ([pins,otherPins] : CNF Nat),(p.map Prod.fst).Nodup ∧ p.toFinset.card ≤ 3 := by
    intro p used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> decide
  have unique : ∀ r ∈ base n,r.Nodup := HornPair.linear_unique (formula_linear n fun _ => true)
  have no : Probe.scan 0 ((base n).restrictList otherPins) = false :=
    Bool.eq_false_iff.mpr fun hit => Probe.scan_sound hit (other_pins_sat n)
  rw [batch_exact unique eligible]
  simp only [List.map_cons,List.map_nil,base_refutes,no]

def window (i : Nat) : Clause Nat := [(i,true),(i+1,true),(i+2,true)]

private theorem window_unique (i : Nat) : ((window i).map Prod.fst).Nodup := by
  change [i,i+1,i+2].Nodup
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩⟩
  · intro alongside
    rcases List.mem_cons.mp alongside with equal | later
    · omega
    · have equal := List.mem_singleton.mp later
      omega
  · intro alongside
    have equal := List.mem_singleton.mp alongside
    omega

theorem window_forces {n i j : Nat} (lo : i ≤ j) (hi : j < n+6) : Derives (base n) (window i) (j,true) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases initial : j < i+3
    · apply Derives.pin
      have here : j = i ∨ j = i+1 ∨ j = i+2 := by omega
      rcases here with rfl | rfl | rfl <;> simp [window]
    · let k := j-3
      have idx : k < n+3 := by omega
      have out : k+3 = j := by omega
      rw [← out]
      apply Derives.row (step_mem idx (fun _ => true)) (by simp [SupportClosure.LinearSeeds.UnboundedCore.step])
      intro q hq apart
      simp only [SupportClosure.LinearSeeds.UnboundedCore.step,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ih k (by omega) (by omega) (by omega)
      · exact ih (k+1) (by omega) (by omega) (by omega)
      · exact (apart rfl).elim

theorem window_refutes {n i : Nat} (hi : i ≤ n) : Probe.scan 0 ((base n).restrictList (window i)) = true := by
  apply clash_implies_scan (HornPair.linear_unique (formula_linear n fun _ => true)) (window_unique i)
  have negative : Derives (base n) (window i) (n+5,false) := by
    apply Derives.row (terminal_mem n (fun _ => true)) (by simp [terminal])
    intro q hq apart
    simp only [terminal,List.mem_cons,List.not_mem_nil,or_false,Bool.not_true] at hq
    rcases hq with rfl | rfl | rfl
    · exact window_forces hi (by omega)
    · exact window_forces (by omega) (by omega)
    · exact (apart rfl).elim
  exact .inr ⟨(n+5,false),negative,window_forces (by omega) (by omega)⟩

theorem shared_windows (n : Nat) :
    batch 3 (base n) ((List.range (n+1)).map window) = List.replicate (n+1) true := by
  have unique : ∀ r ∈ base n,r.Nodup := HornPair.linear_unique (formula_linear n fun _ => true)
  have eligible : ∀ p ∈ (List.range (n+1)).map window,(p.map Prod.fst).Nodup ∧ p.toFinset.card ≤ 3 := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨window_unique i,List.toFinset_card_le _⟩
  rw [batch_exact unique eligible,List.map_map]
  calc
    _ = (List.range (n+1)).map (fun _ => true) := by
      apply List.map_congr_left
      intro i hi
      exact window_refutes (by have := List.mem_range.mp hi; omega)
    _ = _ := by simp [List.map_const']

end Coverage

end CanonicalResidual.Probe.SharedSeedConsequences
