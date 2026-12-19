import ResidualColourPaletteBoundaryGateWitnessPath

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath

open Cslib.Logic.PL
open Support (Bank Scope Table Setup)
open WitnessSplit (Covered)
open WitnessSeparator (joinAnswers meetAnswers)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Frame := (Table × Clause Nat) × List (CNF Nat)
abbrev Phase := (Table × List (CNF Nat)) × Literal Nat

def role (q : Frame) : WitnessQuotient.Role :=
  ((q.1.1,WitnessSplit.viable q.1),WitnessQuotient.exterior q.2)

def choices (q : Frame) : Clause Nat := WitnessQuotient.representatives (role q)

def phase (q : Phase) : Option Bool :=
  meetAnswers (q.1.2.map fun g => basic (q.1.1,WitnessSeparator.pinned ((q.1.1,q.2),g)))

def answer (q : Frame) : Option Bool :=
  joinAnswers ((choices q).map fun p => phase ((q.1.1,q.2),p))

def test (q : Scope × Clause Nat) : Option Bool :=
  answer ((q.1.1,q.2),WitnessSeparator.sides q)

def pivot (s : Scope) : Option Bool :=
  (s.2.find? fun _ => true).elim (some true) fun r => test (s,r)

def solve (s : Scope) : Option Bool := (basic s).orElse fun _ => pivot s

def direct (s : Scope) : Option Bool :=
  meetAnswers ((WitnessSplit.components s).map fun g => solve (s.1,g))

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else direct (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessPairLearning.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

private theorem meet_complete {xs : List (Option Bool)}
    (defined : ∀ x ∈ xs,∃ b,x = some b) : ∃ b,meetAnswers xs = some b := by
  by_cases seen : xs.contains (some false) = true
  · exact ⟨false,by simp only [meetAnswers,seen,ite_true]⟩
  · have unanimous : xs.all (· == some true) = true := List.all_eq_true.mpr (by
      intro x hx
      obtain ⟨b,rfl⟩ := defined x hx
      cases b
      · exact (seen (List.contains_iff_mem.mpr hx)).elim
      · rfl)
    exact ⟨true,by simp only [meetAnswers,ite_eq_right seen,unanimous,ite_true]⟩

private theorem join_complete {xs : List (Option Bool)}
    (defined : ∀ x ∈ xs,∃ b,x = some b) : ∃ b,joinAnswers xs = some b := by
  by_cases seen : xs.contains (some true) = true
  · exact ⟨true,by simp only [joinAnswers,seen,ite_true]⟩
  · have unanimous : xs.all (· == some false) = true := List.all_eq_true.mpr (by
      intro x hx
      obtain ⟨b,rfl⟩ := defined x hx
      cases b
      · rfl
      · exact (seen (List.contains_iff_mem.mpr hx)).elim)
    exact ⟨false,by simp only [joinAnswers,ite_eq_right seen,unanimous,ite_true]⟩

private theorem pin_agrees {q : Frame} {p a : Literal Nat}
    (equal : WitnessQuotient.profile ((q.1.1,(role q).2),p) =
      WitnessQuotient.profile ((q.1.1,(role q).2),a))
    {g : CNF Nat} (used : g ∈ q.2) :
    WitnessSeparator.pinned ((q.1.1,p),g) = WitnessSeparator.pinned ((q.1.1,a),g) := by
  have indistinguishable := WitnessQuotient.profile_eq_iff.mp equal
  unfold WitnessSeparator.pinned
  apply List.map_congr_left
  intro row hr
  apply List.filter_congr
  intro p hp
  exact indistinguishable p (List.mem_dedup.mpr
    (List.mem_flatten.mpr ⟨row,List.mem_flatten.mpr ⟨g,used,hr⟩,hp⟩))

theorem representative_phases (q : Frame) :
    (∃ p ∈ choices q,∀ g ∈ q.2,Covered q.1.1 (WitnessSeparator.pinned ((q.1.1,p),g))) ↔
    (∃ p ∈ q.1.2,Support.allowedPair q.1.1 p p = true ∧
      ∀ g ∈ q.2,Covered q.1.1 (WitnessSeparator.pinned ((q.1.1,p),g))) := by
  constructor
  · rintro ⟨p,hp,cover⟩
    have kept := List.mem_filter.mp (WitnessQuotient.representatives_subset (role q) hp)
    exact ⟨p,kept.1,kept.2,cover⟩
  · rintro ⟨p,hp,valid,cover⟩
    have inRole : p ∈ (role q).1.2 := List.mem_filter.mpr ⟨hp,valid⟩
    obtain ⟨a,ha,equal⟩ := WitnessQuotient.represents inRole
    exact ⟨a,ha,fun g hg => (pin_agrees equal hg).symm ▸ cover g hg⟩

theorem phase_exact {q : Phase} {b : Bool} (hit : phase q = some b) :
    b = true ↔ ∀ g ∈ q.1.2,Covered q.1.1 (WitnessSeparator.pinned ((q.1.1,q.2),g)) := by
  unfold phase at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((basic_exact bad).mpr (each g hg))
  · exact ⟨fun _ g hg => (basic_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

theorem answer_exact {q : Frame} {b : Bool} (hit : answer q = some b) :
    b = true ↔ ∃ p ∈ q.1.2,Support.allowedPair q.1.1 p p = true ∧
      ∀ g ∈ q.2,Covered q.1.1 (WitnessSeparator.pinned ((q.1.1,p),g)) := by
  rw [← representative_phases]
  unfold answer at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    rintro ⟨p,hp,each⟩
    have bad := WitnessSeparator.join_false hit _ (List.mem_map_of_mem hp)
    exact Bool.noConfusion ((phase_exact bad).mpr each)
  · obtain ⟨p,hp,good⟩ := List.mem_map.mp (WitnessSeparator.join_true hit)
    exact ⟨fun _ => ⟨p,hp,(phase_exact good).mp rfl⟩,fun _ => rfl⟩

theorem answer_complete {q : Frame} (small : ∀ g ∈ q.2,g.length ≤ 3) : ∃ b,answer q = some b := by
  unfold answer
  apply join_complete
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  unfold phase
  apply meet_complete
  intro y hy
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hy
  apply basic_complete
  simpa only [WitnessSeparator.pinned,List.length_map] using small g hg

theorem test_exact {s : Scope} {r : Clause Nat} {b : Bool} (used : r ∈ s.2)
    (hit : test (s,r) = some b) : b = true ↔ Covered s.1 s.2 :=
  (answer_exact hit).trans (WitnessSeparator.separator_exact used).symm

private theorem sides_shorter {s : Scope} {r : Clause Nat} (used : r ∈ s.2)
    {g : CNF Nat} (side : g ∈ WitnessSeparator.sides (s,r)) : g.length < s.2.length := by
  have shorter : (WitnessSeparator.remaining (s,r)).length < s.2.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,used,by simp⟩
  obtain ⟨gidx,_,rfl⟩ := List.mem_map.mp side
  apply lt_of_le_of_lt ?_ shorter
  unfold WitnessSplit.piece
  rw [List.length_map]
  exact (List.length_filter_le ..).trans_eq (List.length_zipIdx ..)

theorem pivot_exact {s : Scope} {b : Bool} (hit : pivot s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  cases h : s.2.find? (fun _ => true) with
  | none =>
    have empty : s.2 = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun r hr => List.find?_eq_none.mp h r hr rfl)
    have eq : b = true := by simpa [pivot,h,eq_comm] using hit
    rw [empty]
    exact ⟨fun _ => ⟨[],fun _ hn => hn,rfl,by simp⟩,fun _ => eq⟩
  | some r => exact test_exact (List.mem_of_find?_eq_some h) (by simpa [pivot,h] using hit)

theorem pivot_complete {s : Scope} (width : s.2.length ≤ 4) : ∃ b,pivot s = some b := by
  cases h : s.2.find? (fun _ => true) with
  | none => exact ⟨true,by simp [pivot,h]⟩
  | some r =>
    have used := List.mem_of_find?_eq_some h
    obtain ⟨b,hb⟩ := answer_complete (q := ((s.1,r),WitnessSeparator.sides (s,r))) (by
      intro g hg
      have less := sides_shorter used hg
      omega)
    exact ⟨b,by simpa [pivot,h,test] using hb⟩

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  cases h : basic s with
  | none => exact pivot_exact (by simpa [solve,h] using hit)
  | some r =>
    have eq : r = b := by simpa [solve,h] using hit
    exact eq ▸ basic_exact h

theorem solve_complete {s : Scope} (width : s.2.length ≤ 4) :
    ∃ b,solve s = some b ∧ (b = true ↔ Covered s.1 s.2) := by
  have done : ∃ b,solve s = some b := by
    cases h : basic s with
    | none =>
      obtain ⟨b,hb⟩ := pivot_complete (s := s) width
      exact ⟨b,by simpa [solve,h] using hb⟩
    | some b => exact ⟨b,by simp [solve,h]⟩
  obtain ⟨b,hb⟩ := done
  exact ⟨b,hb,solve_exact hb⟩

theorem direct_complete {s : Scope} (width : ∀ g ∈ WitnessSplit.components s,g.length ≤ 4) :
    ∃ b,direct s = some b := by
  unfold direct
  apply meet_complete
  intro x hx
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,_⟩ := solve_complete (s := (s.1,g)) (width g hg)
  exact ⟨b,hb⟩

theorem direct_exact {s : Scope} {b : Bool} (hit : direct s = some b) :
    b = true ↔ ∀ g ∈ WitnessSplit.components s,Covered s.1 g := by
  change meetAnswers _ = some b at hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((solve_exact bad).mpr (each g hg))
  · exact ⟨fun _ g hg => (solve_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((WitnessSeparator.board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i live
    have sat : (Cones.board f).Satisfiable :=
      not_not.mp (fun no => live ((WitnessSeparator.board_flag f).mpr no))
    exact (direct_exact hit).trans ⟨fun each => (WitnessSplit.decomposition_exact f).mpr ⟨sat,each⟩,
      fun yes => ((WitnessSplit.decomposition_exact f).mp yes).2⟩

theorem run_bank_exact {b : Bank} {r : Bool} (hit : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessPairLearning.run_bank_exact (by simpa [runBank,h] using hit)
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath
