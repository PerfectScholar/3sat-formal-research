import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceExamples
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutTailBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

open SignedSharing (Form Triple rowHolds)
open Dominance.Checkpoint (input front back)

set_option maxHeartbeats 1650000

def firstExtra (n : Nat) : Nat := 5*n+2
def secondExtra (n : Nat) : Nat := firstExtra n+1

def extras (n : Nat) : Query := ([(0,firstExtra n,secondExtra n),(1,firstExtra n,secondExtra n)],0,1)

def combined (n : Nat) : Query := ((input n).1 ++ (extras n).1,0,1)

theorem prepared_append (f g : Form) (pins : Ports.Ends)
    (noF : (prepare (f,pins)).1 = []) (noG : (prepare (g,pins)).1 = []) :
    prepare (f++g,pins) = ([],(prepare (f,pins)).2++(prepare (g,pins)).2) := by
  have joined : obligations (f++g,pins) = obligations (f,pins) ++ obligations (g,pins) := by
    simp [obligations,List.filter_append]
  have emptyFilter (cs : Clauses) (blank : mandatory cs = []) :
      (cs.filter fun c => c.1 == c.2) = [] := by
    cases listed : cs.filter (fun c => c.1 == c.2) with
    | nil => rfl
    | cons c cs' =>
      have member : c ∈ cs.filter (fun c => c.1 == c.2) := by rw [listed]; exact List.mem_cons_self
      have impossible : c.1 ∈ mandatory cs :=
        List.mem_dedup.mpr (List.mem_map_of_mem member)
      rw [blank] at impossible
      exact (List.not_mem_nil impossible).elim
  have unitFree : mandatory (obligations (f++g,pins)) = [] := by
    change mandatory (obligations (f,pins)) = [] at noF
    change mandatory (obligations (g,pins)) = [] at noG
    rw [joined,mandatory,List.filter_append,emptyFilter _ noF,emptyFilter _ noG]
    rfl
  change (mandatory (obligations (f++g,pins)),residual (obligations (f++g,pins)) _) = _
  rw [unitFree]
  change ([],residual (obligations (f++g,pins)) []) =
    ([],residual (obligations (f,pins)) (prepare (f,pins)).1 ++
      residual (obligations (g,pins)) (prepare (g,pins)).1)
  simp [noF,noG,residual,joined]

private theorem extras_no_mandatory (n : Nat) : (prepare (extras n)).1 = [] := by
  have a : 1 < firstExtra n := by unfold firstExtra; omega
  have b : firstExtra n < secondExtra n := by simp [secondExtra]
  have c : 1 < secondExtra n := a.trans b
  have a0 : 0 < firstExtra n := by omega
  have b0 : 0 < secondExtra n := by omega
  simp [extras,prepare,obligations,alreadyTrue,options,Ports.Closure.tautology,mandatory,edge,
    a0.ne,a0.ne',b0.ne,a.ne,a.ne',c.ne,c.ne',b.ne,
    min_eq_left a.le,min_eq_left c.le,min_eq_left b.le,
    max_eq_right a.le,max_eq_right c.le,max_eq_right b.le]

theorem combined_snapshot (n : Nat) :
    snapshot (combined n) = ((0,1),[],front n ++ (back n ++ (prepare (extras n)).2)) := by
  have base := congrArg Prod.snd (Dominance.Checkpoint.snapshot_exact n)
  change prepare (input n) = ([],front n ++ back n) at base
  have noBase := congrArg Prod.fst base
  have append := prepared_append (input n).1 (extras n).1 (0,1) noBase (extras_no_mandatory n)
  unfold snapshot
  change ((0,1),prepare ((input n).1 ++ (extras n).1,0,1)) = _
  rw [append]
  change ((0,1),[],(prepare (input n)).2 ++ (prepare (extras n)).2) = _
  rw [base,List.append_assoc]

private theorem rows (n : Nat) :
    (0,firstExtra n,secondExtra n) ∈ (combined n).1 ∧
      (1,firstExtra n,secondExtra n) ∈ (combined n).1 := by
  exact ⟨List.mem_append_right _ (by simp [extras]),List.mem_append_right _ (by simp [extras])⟩

theorem after_one {q : Query} {p x y : Nat} (row : (p,x,y) ∈ q.1)
    (px : p ≠ x) (py : p ≠ y) : x ∈ wave q p 1 ∧ y ∈ wave q p 1 := by
  have named (v : Nat) (occur : v ∈ Pivot.rowNames (p,x,y)) : v ∈ (frame q).2.1 := by
    have live : v ∈ Pivot.names q.1 := List.mem_flatMap.mpr ⟨_,row,occur⟩
    simp [frame,Ports.Closure.keys,live]
  have enter (v : Nat) (distinct : p ≠ v) (used : v ∈ Pivot.rowNames (p,x,y))
      (option : edge p v ∈ rowEdges (p,x,y)) : v ∈ wave q p 1 := by
    have neq := (edge_equal p v id).not.mpr distinct
    have link : edge p v ∈ support q.1 :=
      List.mem_dedup.mpr (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨_,row,option⟩,bne_iff_ne.mpr neq⟩)
    change v ∈ grow (frame q) [p]
    apply grow_follows (x := p) (by simp) (named v used)
    change (p,v) ∈ support q.1 ∨ (v,p) ∈ support q.1
    rcases Nat.le_total p v with h | h
    · exact .inl (by simpa [edge,min_eq_left h,max_eq_right h] using link)
    · exact .inr (by simpa [edge,min_eq_right h,max_eq_left h] using link)
  exact ⟨enter x px (by simp [Pivot.rowNames]) (by simp [rowEdges]),
    enter y py (by simp [Pivot.rowNames]) (by simp [rowEdges])⟩

theorem combined_same_profile (n : Nat) : SameProfile (combined n) (firstExtra n) (secondExtra n) := by
  have finish (p : Nat) (pin : p = 0 ∨ p = 1) (used : (p,firstExtra n,secondExtra n) ∈ (combined n).1) (i : Nat) :
      firstExtra n ∈ wave (combined n) p i ↔ secondExtra n ∈ wave (combined n) p i := by
    have p1 : p ≠ firstExtra n := by rcases pin with rfl | rfl <;> (unfold firstExtra; omega)
    have p2 : p ≠ secondExtra n := by rcases pin with rfl | rfl <;> (unfold secondExtra firstExtra; omega)
    cases i with
    | zero => change firstExtra n ∈ [p] ↔ secondExtra n ∈ [p]; simp [p1.symm,p2.symm]
    | succ i =>
      have named : p ∈ (frame (combined n)).2.1 := by
        rcases pin with rfl | rfl <;> simp [frame,Ports.Closure.keys,combined]
      have both := after_one used p1 p2
      exact ⟨fun _ => wave_nested named (Nat.succ_le_succ (Nat.zero_le i)) both.2,
        fun _ => wave_nested named (Nat.succ_le_succ (Nat.zero_le i)) both.1⟩
  intro i
  exact ⟨finish 0 (.inl rfl) (rows n).1 i,finish 1 (.inr rfl) (rows n).2 i⟩

private theorem equal_twins_fail {n : Nat} {seen : List Nat}
    (same : firstExtra n ∈ seen ↔ secondExtra n ∈ seen) : passes (combined n) seen ≠ true := by
  intro passed
  rw [passes,Bool.and_eq_true,Bool.and_eq_true] at passed
  obtain ⟨hi,lo,works⟩ := passed
  change seen.contains 0 = true at hi
  change (!seen.contains 1) = true at lo
  have lo' : seen.contains 1 = false := by cases h : seen.contains 1 <;> simp_all
  have eq : seen.contains (firstExtra n) = seen.contains (secondExtra n) :=
    Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using same)
  have high := (rowCheck_exact ..).mp (List.all_eq_true.mp works _ (rows n).1)
  have low := (rowCheck_exact ..).mp (List.all_eq_true.mp works _ (rows n).2)
  change seen.contains 0 = seen.contains (firstExtra n) ∨
    seen.contains 0 = seen.contains (secondExtra n) at high
  change seen.contains 1 = seen.contains (firstExtra n) ∨
    seen.contains 1 = seen.contains (secondExtra n) at low
  rw [← eq,or_self,hi] at high
  rw [← eq,or_self,lo'] at low
  exact Bool.noConfusion (high.trans low.symm)

theorem combined_declines_layers (n : Nat) : LayerCut.finds (combined n) = false := by
  apply Bool.eq_false_iff.mpr
  intro someLayer
  obtain ⟨i,_,passed⟩ := (LayerCut.finds_exact _).mp someLayer
  exact equal_twins_fail ((combined_same_profile n i).1) passed

theorem combined_declines_race (n : Nat) : finds (combined n) = false := by
  apply Bool.eq_false_iff.mpr
  intro success
  exact equal_twins_fail (same_profile_wins (combined_same_profile n) _) success

theorem combined_pinned (n : Nat) : Pinned (combined n) := by
  have base :
      SignedSharing.Source (input n).1 (([0] : List Nat).contains) := by
    have report := checkpoint_radius_zero n
    rw [passes,Bool.and_eq_true,Bool.and_eq_true] at report
    exact fun r listed => (rowCheck_exact ..).mp (List.all_eq_true.mp report.2.2 r listed)
  refine ⟨fun v => ([0] : List Nat).contains v || v == firstExtra n,?_,by rfl,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with earlier | later
    · have below (v : Nat) (name : v ∈ Pivot.rowNames r) : v ≠ firstExtra n :=
        Nat.ne_of_lt (Dominance.Checkpoint.input_name_bound earlier name)
      have keep (v : Nat) (name : v ∈ Pivot.rowNames r) :
          (([0] : List Nat).contains v || v == firstExtra n) = ([0] : List Nat).contains v := by
        simp [below v name]
      have equalities := base r earlier
      change (([0] : List Nat).contains r.1 || r.1 == firstExtra n) =
          (([0] : List Nat).contains r.2.1 || r.2.1 == firstExtra n) ∨
        (([0] : List Nat).contains r.1 || r.1 == firstExtra n) =
          (([0] : List Nat).contains r.2.2 || r.2.2 == firstExtra n)
      rw [keep _ (by simp [Pivot.rowNames]),keep _ (by simp [Pivot.rowNames]),keep _ (by simp [Pivot.rowNames])]
      exact equalities
    · simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at later
      have bigger : firstExtra n < secondExtra n := by simp [secondExtra]
      have positive : 0 < secondExtra n := by unfold secondExtra firstExtra; omega
      have biggerOne : 1 < firstExtra n := by unfold firstExtra; omega
      rcases later with rfl | rfl
      · exact .inl (by change true = ([0].contains (firstExtra n) || firstExtra n == firstExtra n); simp)
      · refine .inr ?_
        change (([0] : List Nat).contains 1 || 1 == firstExtra n) =
          (([0] : List Nat).contains (secondExtra n) || secondExtra n == firstExtra n)
        simp [biggerOne.ne,positive.ne',bigger.ne']
  · change (([0] : List Nat).contains 1 || 1 == firstExtra n) = false
    have h : 1 ≠ firstExtra n := by unfold firstExtra; omega
    simp [h]

theorem combined_declines_below_exponential {n cap : Nat} (small : cap < 2^n) :
    solve cap (combined n) = none := by
  have keepTail : names (back n) ⊆ names (back n ++ (prepare (extras n)).2) := by
    intro v hv
    simp only [names,List.flatMap_append]
    exact List.mem_append_left _ hv
  have fail := Dominance.Checkpoint.solver_declines_with_larger_suffix
    (combined_snapshot n) keepTail small
  simp [solve,LayerCut.solve,combined_declines_layers,combined_declines_race,fail]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
