import ResidualColourPaletteBoundaryGateWitnessBinary

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary

open Cslib.Logic.PL
open Support (Bank Scope Table Setup)
open WitnessSplit (Covered)
open WitnessSeparator (Catalog Memo compatibleWith joinAnswers meetAnswers readAnswer)
open WitnessPairSeparator (Cut Frame Labels Pins Side admissible admissible_exact pairPinned)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

def memo (q : Side) : Memo :=
  (WitnessPairSeparator.keys q).map fun g => (g,decideLocal (q.1.1,g))

def catalog (q : Frame) : Catalog := q.2.map fun g => (g,memo (q.1,g))

def answerReduced (q : Frame) : Option Bool :=
  let stored := catalog q
  joinAnswers ((admissible q.1).map fun p => WitnessPairSeparator.phase ((q.1.1,stored),p))

def answer (q : Frame) : Option Bool := answerReduced (WitnessQuotient.reduced q)

def withSides (q : Frame) : Option Bool := if 2 ≤ q.2.length then answer q else none

def test (q : Cut) : Option Bool := withSides ((q.1.1,q.2),WitnessPairSeparator.sides q)

def second (s : Scope × Clause Nat) : Option Bool :=
  (WitnessSeparator.remaining s).findSome? fun c => test (s.1,(s.2,c))

def sweep (s : Scope) : Option Bool := s.2.findSome? fun c => second (s,c)

def direct (s : Scope) : Option Bool :=
  meetAnswers ((WitnessSplit.components s).map fun g => decideLocal (s.1,g))

def solve (s : Scope) : Option Bool := (direct s).orElse fun _ => sweep s

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessQuotient.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

private theorem memo_read {q : Side} {p : Pins} (left : p.1 ∈ q.1.2.1) (right : p.2 ∈ q.1.2.2) :
    readAnswer (memo q,pairPinned ((q.1.1,p),q.2)) = decideLocal (q.1.1,pairPinned ((q.1.1,p),q.2)) := by
  let mask := pairPinned ((q.1.1,p),q.2)
  have used : mask ∈ WitnessPairSeparator.keys q := by
    dsimp only [mask]
    rcases p with ⟨u,v⟩
    rw [← WitnessPairSeparator.intersect_pinned]
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨_,
      List.mem_dedup.mpr (List.mem_map_of_mem left),
      List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem right))⟩)
  change ((Option.map Prod.snd ((memo q).find? fun e => e.1 == mask)).getD none) = _
  cases h : (memo q).find? (fun e => e.1 == mask) with
  | none =>
    have recorded := List.mem_map_of_mem (f := fun g => (g,decideLocal (q.1.1,g))) used
    exact (List.find?_eq_none.mp h _ recorded (beq_self_eq_true _)).elim
  | some e =>
    have check : e.1 = mask := beq_iff_eq.mp (List.find?_some (p := fun e : CNF Nat × Option Bool => e.1 == mask) h)
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    exact congrArg (fun g => decideLocal (q.1.1,g)) check

private theorem meet_exact {gs : List (CNF Nat)} {t : Table} {b : Bool}
    (hit : meetAnswers (gs.map fun g => decideLocal (t,g)) = some b) :
    b = true ↔ ∀ g ∈ gs,Covered t g := by
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro all
    obtain ⟨g,hg,bad⟩ := List.mem_map.mp (WitnessSeparator.meet_false hit)
    exact Bool.noConfusion ((decide_local_exact bad).mpr (all g hg))
  · exact ⟨fun _ g hg => (decide_local_exact
      (WitnessSeparator.meet_true hit _ (List.mem_map_of_mem hg))).mp rfl,fun _ => rfl⟩

private theorem meet_complete {xs : List (Option Bool)}
    (defined : ∀ x ∈ xs,∃ b,x = some b) : ∃ b,meetAnswers xs = some b := by
  by_cases seen : xs.contains (some false) = true
  · exact ⟨false,by simp only [meetAnswers,seen,ite_true]⟩
  · have unanimous : xs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨b,rfl⟩ := defined x hx
      cases b
      · exact (seen (List.contains_iff_mem.mpr hx)).elim
      · rfl
    exact ⟨true,by simp only [meetAnswers,ite_eq_right seen,unanimous,ite_true]⟩

private theorem join_complete {xs : List (Option Bool)}
    (defined : ∀ x ∈ xs,∃ b,x = some b) : ∃ b,joinAnswers xs = some b := by
  by_cases seen : xs.contains (some true) = true
  · exact ⟨true,by simp only [joinAnswers,seen,ite_true]⟩
  · have unanimous : xs.all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨b,rfl⟩ := defined x hx
      cases b
      · rfl
      · exact (seen (List.contains_iff_mem.mpr hx)).elim
    exact ⟨false,by simp only [joinAnswers,ite_eq_right seen,unanimous,ite_true]⟩

def FrameCovered (q : Frame) : Prop :=
  ∃ p ∈ admissible q.1,∀ g ∈ q.2,Covered q.1.1 (pairPinned ((q.1.1,p),g))

theorem quotient_cover (q : Frame) : FrameCovered (WitnessQuotient.reduced q) ↔ FrameCovered q := by
  let t := q.1.1
  let xs := q.1.2.1
  let ys := q.1.2.2
  let out := WitnessQuotient.exterior q.2
  let left : WitnessQuotient.Role := ((t,xs),ys ++ out)
  let right : WitnessQuotient.Role := ((t,ys),xs ++ out)
  have symm (p l : Literal Nat) : compatibleWith ((t,p),l) = compatibleWith ((t,l),p) := by
    simp only [compatibleWith,Bool.and_comm]
  constructor
  · rintro ⟨p,used,all⟩
    obtain ⟨hl,hr,gate⟩ := admissible_exact.mp used
    exact ⟨p,admissible_exact.mpr ⟨WitnessQuotient.representatives_subset left hl,
      WitnessQuotient.representatives_subset right hr,gate⟩,all⟩
  · rintro ⟨⟨p,l⟩,used,all⟩
    obtain ⟨hp,hl,gate⟩ := admissible_exact.mp used
    obtain ⟨a,ha,eqP⟩ := WitnessQuotient.represents (q := left) hp
    obtain ⟨b,hb,eqL⟩ := WitnessQuotient.represents (q := right) hl
    have sameP := WitnessQuotient.profile_eq_iff.mp eqP
    have sameL := WitnessQuotient.profile_eq_iff.mp eqL
    have swap : compatibleWith ((t,a),b) = true := calc
      compatibleWith ((t,a),b) = compatibleWith ((t,b),a) := symm a b
      _ = compatibleWith ((t,l),a) := sameL a
        (List.mem_append_left _ (WitnessQuotient.representatives_subset left ha))
      _ = compatibleWith ((t,a),l) := symm l a
      _ = compatibleWith ((t,p),l) := sameP l (List.mem_append_left _ hl)
      _ = true := gate
    refine ⟨(a,b),admissible_exact.mpr ⟨ha,hb,swap⟩,?_⟩
    intro g hg
    have visible (v : Literal Nat) (hv : v ∈ g.flatten) : v ∈ out := by
      obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp hv
      exact List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,List.mem_flatten.mpr ⟨g,hg,hr⟩,hm⟩)
    have identical := WitnessQuotient.pair_masks_congr (g := g)
      (fun v hv => sameP v (List.mem_append_right _ (visible v hv)))
      (fun v hv => sameL v (List.mem_append_right _ (visible v hv)))
    exact identical ▸ all g hg

private theorem phase_replay {q : Frame} {p : Pins} (used : p ∈ admissible q.1) :
    WitnessPairSeparator.phase ((q.1.1,catalog q),p) =
      meetAnswers (q.2.map fun g => decideLocal (q.1.1,pairPinned ((q.1.1,p),g))) := by
  obtain ⟨left,right,_⟩ := admissible_exact.mp used
  simp only [WitnessPairSeparator.phase,catalog,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro g _
  exact memo_read (q := (q.1,g)) (p := p) left right

private theorem phase_exact {q : Frame} {p : Pins} {b : Bool} (used : p ∈ admissible q.1)
    (hit : WitnessPairSeparator.phase ((q.1.1,catalog q),p) = some b) :
    b = true ↔ ∀ g ∈ q.2,Covered q.1.1 (pairPinned ((q.1.1,p),g)) := by
  rw [phase_replay used] at hit
  have flat : meetAnswers ((q.2.map fun g => pairPinned ((q.1.1,p),g)).map
      fun g => decideLocal (q.1.1,g)) = some b := by
    simpa only [List.map_map,Function.comp_def] using hit
  simpa only [List.forall_mem_map] using meet_exact flat

private theorem answer_reduced_exact {q : Frame} {b : Bool} (hit : answerReduced q = some b) :
    b = true ↔ FrameCovered q := by
  let values := (admissible q.1).map fun p => WitnessPairSeparator.phase ((q.1.1,catalog q),p)
  have found : joinAnswers values = some b := hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    rintro ⟨p,hp,cover⟩
    have bad := WitnessSeparator.join_false found _ (List.mem_map_of_mem hp)
    exact Bool.noConfusion ((phase_exact (q := q) hp bad).mpr cover)
  · obtain ⟨p,hp,good⟩ := List.mem_map.mp (WitnessSeparator.join_true found)
    exact ⟨fun _ => ⟨p,hp,(phase_exact (q := q) hp good).mp rfl⟩,fun _ => rfl⟩

theorem frame_answer_exact {q : Frame} {b : Bool} (hit : answer q = some b) :
    b = true ↔ FrameCovered q :=
  (answer_reduced_exact hit).trans (quotient_cover q)

theorem frame_complete {q : Frame}
    (binary : ∀ p ∈ admissible (WitnessQuotient.reduced q).1,∀ g ∈ q.2,
      fits (pairPinned ((q.1.1,p),g)) = true) :
    ∃ b,answer q = some b ∧ (b = true ↔ FrameCovered q) := by
  let frame := WitnessQuotient.reduced q
  let values := (admissible frame.1).map fun p => WitnessPairSeparator.phase ((frame.1.1,catalog frame),p)
  obtain ⟨b,hb⟩ := join_complete (xs := values) (by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    rw [phase_replay hp]
    apply meet_complete
    intro a ha
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
    obtain ⟨c,hc,_⟩ := decide_local_complete
      (s := (frame.1.1,pairPinned ((frame.1.1,p),g))) (binary p hp g hg)
    exact ⟨c,hc⟩)
  exact ⟨b,hb,frame_answer_exact hb⟩

theorem cut_answer_exact {q : Cut} {b : Bool} (left : q.2.1 ∈ q.1.2) (right : q.2.2 ∈ q.1.2)
    (valid : ∀ r ∈ q.1.2,∀ p ∈ r,Support.allowedPair q.1.1 p p = true)
    (hit : answer ((q.1.1,q.2),WitnessPairSeparator.sides q) = some b) :
    b = true ↔ Covered q.1.1 q.1.2 := by
  rw [frame_answer_exact hit,WitnessPairSeparator.pair_separator_exact left right]
  constructor
  · rintro ⟨p,hp,cover⟩
    obtain ⟨hl,hr,_⟩ := admissible_exact.mp hp
    exact ⟨p,hp,valid _ left _ hl,valid _ right _ hr,cover⟩
  · rintro ⟨p,hp,_,_,cover⟩
    exact ⟨p,hp,cover⟩

theorem direct_exact {s : Scope} {b : Bool} (hit : direct s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  rw [meet_exact hit]
  constructor
  · intro pieces
    obtain ⟨ps,sub,clique,cover⟩ := WitnessSplit.covered_join (WitnessSplit.components_separate s) pieces
    exact ⟨ps,fun p hp => by
      obtain ⟨r,hr,used⟩ := List.mem_flatten.mp (sub hp)
      exact List.mem_flatten.mpr ⟨r,(WitnessSplit.components_cover ..).mp hr,used⟩,
      clique,fun r hr => cover r ((WitnessSplit.components_cover ..).mpr hr)⟩
  · rintro ⟨ps,_,clique,cover⟩ g hg
    let selected := ps.filter g.flatten.contains
    refine ⟨selected,fun p hp => List.contains_iff_mem.mp (List.mem_filter.mp hp).2,?_,?_⟩
    · exact (Witness.clique_exact _).mpr (fun _ hp _ hq =>
        (Witness.clique_exact _).mp clique _ (List.mem_filter.mp hp).1 _ (List.mem_filter.mp hq).1)
    · intro r hr
      obtain ⟨p,hp,used⟩ := cover r ((WitnessSplit.components_cover ..).mp (List.mem_flatten.mpr ⟨g,hg,hr⟩))
      exact ⟨p,hp,List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr (List.mem_flatten.mpr ⟨r,hr,hp⟩)⟩⟩

theorem sweep_exact {s : Scope} {b : Bool} (valid : ∀ r ∈ s.2,∀ p ∈ r,Support.allowedPair s.1 p p = true)
    (hit : sweep s = some b) : b = true ↔ Covered s.1 s.2 := by
  obtain ⟨r,used,detail⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨a,ha,done⟩ := List.exists_of_findSome?_eq_some detail
  unfold test withSides at done
  split at done
  · exact cut_answer_exact used (List.mem_filter.mp ha).1 valid done
  · cases done

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((WitnessSeparator.board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i yes
    let s : Scope := ((Support.setup f).1.1,WitnessSplit.trim (Support.setup f).1)
    have valid : ∀ r ∈ s.2,∀ p ∈ r,Support.allowedPair s.1 p p = true := by
      intro r hr p hp
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
      exact (List.mem_filter.mp hp).2
    have cover : b = true ↔ Covered s.1 s.2 := by
      change solve s = some b at hit
      cases h : direct s with
      | none => exact sweep_exact valid (by simpa [solve,h] using hit)
      | some v => exact direct_exact (by simpa [solve,h] using hit)
    exact cover.trans (WitnessSeparator.live_cover_exact (not_not.mp (fun h => yes
      ((WitnessSeparator.board_flag f).mpr h))))

theorem run_bank_exact {b : Bank} {r : Bool} (hit : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none =>
    have reply : WitnessQuotient.runBank b = some r := by simpa [runBank,h] using hit
    rw [WitnessQuotient.run_bank_eq] at reply
    exact WitnessPairSeparator.run_bank_exact reply
  | some v =>
    have same : v = r := by simpa [runBank,h] using hit
    exact same ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (hit : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,found⟩ := Option.bind_eq_some_iff.mp hit
  exact (run_bank_exact found).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessBinary
