import ResidualColourPaletteBoundaryGateWitnessSeparator

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairSeparator

open Cslib.Logic.PL Cslib.Complexity
open Support (Bank Table Scope Setup)
open WitnessSplit (Covered Separate)
open WitnessSeparator (compatibleWith remaining localAnswer readAnswer meetAnswers joinAnswers)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

abbrev Roots := Clause Nat × Clause Nat
abbrev Pins := Literal Nat × Literal Nat
abbrev Cut := Scope × Roots
abbrev Labels := Table × Roots
abbrev Frame := Labels × List (CNF Nat)
abbrev Side := Labels × CNF Nat

def tailRows (q : Cut) : CNF Nat :=
  remaining ((q.1.1,remaining (q.1,q.2.1)),q.2.2)

def sides (q : Cut) : List (CNF Nat) := WitnessSplit.components (q.1.1,tailRows q)

def intersectRows (q : CNF Nat × CNF Nat) : CNF Nat :=
  (q.1.zip q.2).map fun e => e.1.filter e.2.contains

def pairPinned (q : (Table × Pins) × CNF Nat) : CNF Nat :=
  WitnessSeparator.pinned ((q.1.1,q.1.2.2),WitnessSeparator.pinned ((q.1.1,q.1.2.1),q.2))

def keys (q : Side) : List (CNF Nat) :=
  let left := WitnessSeparator.keys ((q.1.1,q.1.2.1),q.2)
  let right := WitnessSeparator.keys ((q.1.1,q.1.2.2),q.2)
  (left.flatMap fun a => right.map fun b => intersectRows (a,b)).dedup

def memo (q : Side) : WitnessSeparator.Memo := (keys q).map fun g => (g,localAnswer (q.1.1,g))

def catalog (q : Frame) : WitnessSeparator.Catalog := q.2.map fun g => (g,memo (q.1,g))

def phase (q : (Table × WitnessSeparator.Catalog) × Pins) : Option Bool :=
  meetAnswers (q.1.2.map fun e => readAnswer (e.2,pairPinned ((q.1.1,q.2),e.1)))

def admissible (q : Labels) : List Pins :=
  q.2.1.flatMap fun p => (q.2.2.filter fun l => compatibleWith ((q.1,p),l)).map (p, ·)

def answer (q : Frame) : Option Bool :=
  let stored := catalog q
  joinAnswers ((admissible q.1).map fun p => phase ((q.1.1,stored),p))

def withSides (q : Frame) : Option Bool :=
  if 2 ≤ q.2.length then answer q else none

def test (q : Cut) : Option Bool := withSides ((q.1.1,q.2),sides q)

def second (q : Scope × Clause Nat) : Option Bool :=
  (remaining q).findSome? fun c => test (q.1,(q.2,c))

def sweep (s : Scope) : Option Bool := s.2.findSome? fun c => second (s,c)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else sweep (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessSeparator.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem intersect_pinned (t : Table) (p l : Literal Nat) (g : CNF Nat) :
    intersectRows (WitnessSeparator.pinned ((t,p),g),WitnessSeparator.pinned ((t,l),g)) =
      pairPinned ((t,(p,l)),g) := by
  induction g with
  | nil => rfl
  | cons c cs ih =>
    change (c.filter (fun x => compatibleWith ((t,p),x))).filter
      (c.filter (fun x => compatibleWith ((t,l),x))).contains ::
      intersectRows (WitnessSeparator.pinned ((t,p),cs),WitnessSeparator.pinned ((t,l),cs)) =
      (c.filter (fun x => compatibleWith ((t,p),x))).filter (fun x => compatibleWith ((t,l),x)) ::
      pairPinned ((t,(p,l)),cs)
    rw [ih]
    congr 1
    apply List.filter_congr
    intro x hx
    have used := (List.mem_filter.mp hx).1
    rw [Bool.eq_iff_iff,List.contains_iff_mem,List.mem_filter]
    exact and_iff_right used

theorem keys_length (q : Side) : (keys q).length ≤
    (WitnessSeparator.keys ((q.1.1,q.1.2.1),q.2)).length *
      (WitnessSeparator.keys ((q.1.1,q.1.2.2),q.2)).length := by
  unfold keys
  exact (List.dedup_sublist _).length_le.trans (by
    simp [List.length_flatMap,List.map_const'])

private theorem mem_keys {q : Side} {p : Pins} (left : p.1 ∈ q.1.2.1) (right : p.2 ∈ q.1.2.2) :
    pairPinned ((q.1.1,p),q.2) ∈ keys q := by
  rcases p with ⟨u,v⟩
  rw [← intersect_pinned]
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨_,List.mem_dedup.mpr (List.mem_map_of_mem left),
    List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem right))⟩

theorem memo_read {q : Side} {p : Pins} (left : p.1 ∈ q.1.2.1) (right : p.2 ∈ q.1.2.2) :
    readAnswer (memo q,pairPinned ((q.1.1,p),q.2)) = localAnswer (q.1.1,pairPinned ((q.1.1,p),q.2)) := by
  let mask := pairPinned ((q.1.1,p),q.2)
  have offered : mask ∈ keys q := mem_keys left right
  cases h : (memo q).find? (fun e => e.1 == mask) with
  | none =>
    have recorded := List.mem_map_of_mem (f := fun g => (g,localAnswer (q.1.1,g))) offered
    exact (List.find?_eq_none.mp h _ recorded (beq_self_eq_true _)).elim
  | some e =>
    have check : (e.1 == mask) = true := List.find?_some (p := fun e : CNF Nat × Option Bool => e.1 == mask) h
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    change ((Option.map Prod.snd ((memo q).find? fun e => e.1 == mask)).getD none) = _
    rw [h]
    exact congrArg (fun g => localAnswer (q.1.1,g)) (beq_iff_eq.mp check)

theorem admissible_exact {q : Labels} {p : Pins} :
    p ∈ admissible q ↔ p.1 ∈ q.2.1 ∧ p.2 ∈ q.2.2 ∧ compatibleWith ((q.1,p.1),p.2) = true := by
  rcases p with ⟨l,r⟩
  simp only [admissible,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨p,hp,v,⟨hv,gate⟩,rfl,rfl⟩
    exact ⟨hp,hv,gate⟩
  · rintro ⟨hl,hr,gate⟩
    exact ⟨l,hl,r,⟨hr,gate⟩,rfl,rfl⟩

private theorem kept_row {q : Cut} {g : CNF Nat} {r : Clause Nat}
    (hg : g ∈ sides q) (hr : r ∈ g) : r ∈ tailRows q :=
  (WitnessSplit.components_cover ..).mp (List.mem_flatten.mpr ⟨g,hg,hr⟩)

private theorem tail_in {q : Cut} {r : Clause Nat} (used : r ∈ tailRows q) : r ∈ q.1.2 :=
  (List.mem_filter.mp (List.mem_filter.mp used).1).1

private theorem pair_pinned_flatten (q : (Table × Pins) × CNF Nat) : (pairPinned q).flatten ⊆ q.2.flatten :=
  fun _ h => WitnessSeparator.pinned_flatten ((q.1.1,q.1.2.1),q.2)
    (WitnessSeparator.pinned_flatten ((q.1.1,q.1.2.2),WitnessSeparator.pinned ((q.1.1,q.1.2.1),q.2)) h)

private theorem paired_properties {q : (Table × Pins) × CNF Nat} {x : Literal Nat}
    (used : x ∈ (pairPinned q).flatten) :
    compatibleWith ((q.1.1,q.1.2.1),x) = true ∧ compatibleWith ((q.1.1,q.1.2.2),x) = true := by
  obtain ⟨r,hr,atR⟩ := List.mem_flatten.mp used
  simp only [pairPinned,WitnessSeparator.pinned] at hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨before,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨(List.mem_filter.mp (List.mem_filter.mp atR).1).2,(List.mem_filter.mp atR).2⟩

theorem pair_separator_exact {q : Cut} (left : q.2.1 ∈ q.1.2) (right : q.2.2 ∈ q.1.2) :
    Covered q.1.1 q.1.2 ↔ ∃ v ∈ admissible (q.1.1,q.2),
      Support.allowedPair q.1.1 v.1 v.1 = true ∧ Support.allowedPair q.1.1 v.2 v.2 = true ∧
      ∀ g ∈ sides q, Covered q.1.1 (pairPinned ((q.1.1,v),g)) := by
  constructor
  · rintro ⟨ps,_,pairs,pays⟩
    obtain ⟨l,hl,lp⟩ := pays _ left
    obtain ⟨r,hr,rp⟩ := pays _ right
    have good := (Witness.clique_exact _).mp pairs
    have admit : (l,r) ∈ admissible (q.1.1,q.2) :=
      admissible_exact.mpr ⟨hl,hr,Bool.and_eq_true_iff.mpr ⟨good _ lp _ rp,good _ rp _ lp⟩⟩
    refine ⟨(l,r),admit,good _ lp _ lp,good _ rp _ rp,?_⟩
    intro g hg
    let piece := pairPinned ((q.1.1,(l,r)),g)
    let chosen := ps.filter piece.flatten.contains
    have inside {x : Literal Nat} (h : x ∈ chosen) : x ∈ piece.flatten :=
      List.contains_iff_mem.mp (List.mem_filter.mp h).2
    refine ⟨chosen,fun _ h => inside h,(Witness.clique_exact _).mpr (fun x hx y hy =>
      good x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1),?_⟩
    intro row hrow
    have inPiece := hrow
    simp only [pairPinned,WitnessSeparator.pinned] at hrow
    obtain ⟨prev,old,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp old
    obtain ⟨x,hx,selected⟩ := pays c (tail_in (kept_row hg hc))
    have remains : x ∈ (c.filter (fun y => compatibleWith ((q.1.1,l),y))).filter
        (fun y => compatibleWith ((q.1.1,r),y)) :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hx,Bool.and_eq_true_iff.mpr ⟨good _ lp _ selected,
        good _ selected _ lp⟩⟩,Bool.and_eq_true_iff.mpr ⟨good _ rp _ selected,good _ selected _ rp⟩⟩
    exact ⟨x,remains,List.mem_filter.mpr ⟨selected,List.contains_iff_mem.mpr
      (List.mem_flatten.mpr ⟨_,inPiece,remains⟩)⟩⟩
  · rintro ⟨⟨p,l⟩,used,selfP,selfL,each⟩
    obtain ⟨inLeft,inRight,cross⟩ := admissible_exact.mp used
    let gs := sides q
    let pieces := gs.map fun g => pairPinned ((q.1.1,(p,l)),g)
    have apart : pieces.Pairwise (Separate q.1.1) :=
      List.pairwise_map.mpr ((WitnessSplit.components_separate (q.1.1,tailRows q)).imp
        fun h _ hx _ hy => h _ (pair_pinned_flatten _ hx) _ (pair_pinned_flatten _ hy))
    have covered : ∀ g ∈ pieces,Covered q.1.1 g := by
      intro g hg
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
      exact each b hb
    obtain ⟨ps,whereFrom,good,rows⟩ := WitnessSplit.covered_join apart covered
    have belongs {x : Literal Nat} (hx : x ∈ ps) :
        x ∈ q.1.2.flatten ∧ compatibleWith ((q.1.1,p),x) = true ∧ compatibleWith ((q.1.1,l),x) = true := by
      obtain ⟨r,hr,hx'⟩ := List.mem_flatten.mp (whereFrom hx)
      obtain ⟨part,hp,hpart⟩ := List.mem_flatten.mp hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      have atB : x ∈ (pairPinned ((q.1.1,(p,l)),b)).flatten := List.mem_flatten.mpr ⟨r,hpart,hx'⟩
      obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp (pair_pinned_flatten _ atB)
      exact ⟨List.mem_flatten.mpr ⟨c,tail_in (kept_row hb hc),hl⟩,paired_properties atB⟩
    have crossBits := Bool.and_eq_true_iff.mp cross
    refine ⟨p :: l :: ps,List.cons_subset.mpr ⟨List.mem_flatten.mpr ⟨_,left,inLeft⟩,
      List.cons_subset.mpr ⟨List.mem_flatten.mpr ⟨_,right,inRight⟩,fun _ h => (belongs h).1⟩⟩,?_,?_⟩
    · apply (Witness.clique_exact _).mpr
      intro x hx y hy
      change x ∈ p :: l :: ps at hx
      change y ∈ p :: l :: ps at hy
      simp only [List.mem_cons] at hx hy
      rcases hx with xp | xl | hx <;> rcases hy with yp | yl | hy
      · simpa only [xp,yp] using selfP
      · simpa only [xp,yl] using crossBits.1
      · simpa only [xp] using (Bool.and_eq_true_iff.mp (belongs hy).2.1).1
      · simpa only [xl,yp] using crossBits.2
      · simpa only [xl,yl] using selfL
      · simpa only [xl] using (Bool.and_eq_true_iff.mp (belongs hy).2.2).1
      · simpa only [yp] using (Bool.and_eq_true_iff.mp (belongs hx).2.1).2
      · simpa only [yl] using (Bool.and_eq_true_iff.mp (belongs hx).2.2).2
      · exact (Witness.clique_exact _).mp good _ hx _ hy
    · intro r hr
      by_cases onLeft : r = q.2.1
      · exact ⟨p,onLeft.symm ▸ inLeft,List.mem_cons_self⟩
      by_cases onRight : r = q.2.2
      · exact ⟨l,onRight.symm ▸ inRight,List.mem_cons_of_mem _ List.mem_cons_self⟩
      have stay : r ∈ tailRows q := List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hr,by simp [onLeft]⟩,by simp [onRight]⟩
      obtain ⟨g,hg,inG⟩ := List.mem_flatten.mp ((WitnessSplit.components_cover (q.1.1,tailRows q) r).mpr stay)
      let retain := (r.filter (fun x => compatibleWith ((q.1.1,p),x))).filter (fun x => compatibleWith ((q.1.1,l),x))
      have present : retain ∈ pieces.flatten :=
        List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hg,List.mem_map_of_mem (List.mem_map_of_mem inG)⟩
      obtain ⟨x,hx,selected⟩ := rows retain present
      exact ⟨x,(List.mem_filter.mp (List.mem_filter.mp hx).1).1,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ selected)⟩

private theorem phase_exact {q : Frame} {p : Pins} {v : Bool} (used : p ∈ admissible q.1)
    (hit : phase ((q.1.1,catalog q),p) = some v) :
    v = true ↔ ∀ g ∈ q.2,Covered q.1.1 (pairPinned ((q.1.1,p),g)) := by
  obtain ⟨left,right,_⟩ := admissible_exact.mp used
  let replies := (catalog q).map fun e => readAnswer (e.2,pairPinned ((q.1.1,p),e.1))
  have read : meetAnswers replies = some v := hit
  cases v
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨e,inTable,reply⟩ := List.mem_map.mp (WitnessSeparator.meet_false read)
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp inTable
    have found : localAnswer (q.1.1,pairPinned ((q.1.1,p),g)) = some false :=
      (memo_read (q := (q.1,g)) left right).symm.trans reply
    exact Bool.noConfusion ((WitnessSeparator.local_answer_exact found).mpr (each g hg))
  · refine ⟨fun _ => ?_,fun _ => rfl⟩
    intro g hg
    have inTable := List.mem_map_of_mem (f := fun h => (h,memo (q.1,h))) hg
    have reply := WitnessSeparator.meet_true read _ (List.mem_map_of_mem inTable)
    have found : localAnswer (q.1.1,pairPinned ((q.1.1,p),g)) = some true :=
      (memo_read (q := (q.1,g)) left right).symm.trans reply
    exact (WitnessSeparator.local_answer_exact found).mp rfl

theorem answer_exact {q : Cut} {b : Bool} (left : q.2.1 ∈ q.1.2) (right : q.2.2 ∈ q.1.2)
    (valid : ∀ r ∈ q.1.2,∀ p ∈ r,Support.allowedPair q.1.1 p p = true)
    (hit : answer ((q.1.1,q.2),sides q) = some b) : b = true ↔ Covered q.1.1 q.1.2 := by
  let data : Frame := ((q.1.1,q.2),sides q)
  let replies := (admissible data.1).map fun p => phase ((data.1.1,catalog data),p)
  have checked : joinAnswers replies = some b := hit
  rw [pair_separator_exact left right]
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    rintro ⟨p,hp,_,_,possible⟩
    have bad := WitnessSeparator.join_false checked _ (List.mem_map_of_mem hp)
    exact Bool.noConfusion ((phase_exact (q := data) hp bad).mpr possible)
  · obtain ⟨p,hp,good⟩ := List.mem_map.mp (WitnessSeparator.join_true checked)
    obtain ⟨hLeft,hRight,_⟩ := admissible_exact.mp hp
    exact ⟨fun _ => ⟨p,hp,valid _ left _ hLeft,valid _ right _ hRight,
      (phase_exact (q := data) hp good).mp rfl⟩,fun _ => rfl⟩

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
    obtain ⟨r,used,detail⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨s,other,checked⟩ := List.exists_of_findSome?_eq_some detail
    unfold test withSides at checked
    split at checked
    · have valid : ∀ r ∈ WitnessSplit.trim (Support.setup f).1,∀ p ∈ r,
          Support.allowedPair (Support.setup f).1.1 p p = true := by
        intro row hr p hp
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
        exact (List.mem_filter.mp hp).2
      exact (answer_exact used (List.mem_filter.mp other).1 valid checked).trans (WitnessSeparator.live_cover_exact
        (not_not.mp (fun h => yes ((WitnessSeparator.board_flag f).mpr h))))
    · cases checked

theorem run_bank_exact {b : Bank} {r : Bool} (found : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessSeparator.run_bank_exact (by simpa [runBank,h] using found)
  | some v =>
    have eq : v = r := by simpa [runBank,h] using found
    exact eq ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (found : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,hit⟩ := Option.bind_eq_some_iff.mp found
  exact (run_bank_exact hit).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairSeparator
