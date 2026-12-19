import ResidualColourPaletteBoundaryGateWitnessPairSeparator

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessQuotient

open Cslib.Logic.PL Cslib.Complexity
open Support (Bank Scope Table Setup)
open WitnessPairSeparator (Pins Cut Frame)
open WitnessSeparator (compatibleWith)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Role := (Table × Clause Nat) × Clause Nat
abbrev ProfileBank := List (Clause Nat × Literal Nat)

def profile (q : (Table × Clause Nat) × Literal Nat) : Clause Nat :=
  q.1.2.filter fun l => compatibleWith ((q.1.1,q.2),l)

def table (q : Role) : ProfileBank :=
  q.1.2.map fun p => (profile ((q.1.1,q.2),p),p)

def signatures (t : ProfileBank) : List (Clause Nat) := (t.map Prod.fst).dedup

def firstFor (q : ProfileBank × Clause Nat) : Option (Literal Nat) :=
  (q.1.find? fun e => e.1 == q.2).map Prod.snd

def representatives (q : Role) : Clause Nat :=
  let entries := table q
  (signatures entries).filterMap fun sig => firstFor (entries,sig)

def exterior (gs : List (CNF Nat)) : Clause Nat := gs.flatten.flatten.dedup

def reduced (q : Frame) : Frame :=
  let outside := exterior q.2
  let left := representatives ((q.1.1,q.1.2.1),q.1.2.2 ++ outside)
  let right := representatives ((q.1.1,q.1.2.2),q.1.2.1 ++ outside)
  ((q.1.1,(left,right)),q.2)

def answer (q : Frame) : Option Bool := WitnessPairSeparator.answer (reduced q)

def withSides (q : Frame) : Option Bool := if 2 ≤ q.2.length then answer q else none

def test (q : Cut) : Option Bool := withSides ((q.1.1,q.2),WitnessPairSeparator.sides q)

def second (q : Scope × Clause Nat) : Option Bool :=
  (WitnessSeparator.remaining q).findSome? fun c => test (q.1,(q.2,c))

def sweep (s : Scope) : Option Bool := s.2.findSome? fun c => second (s,c)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else sweep (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessSeparator.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

private theorem first_for_record {q : ProfileBank × Clause Nat} {p : Literal Nat}
    (found : firstFor q = some p) : (q.2,p) ∈ q.1 := by
  unfold firstFor at found
  obtain ⟨e,used,ret⟩ := Option.map_eq_some_iff.mp found
  have key : e.1 = q.2 :=
    beq_iff_eq.mp (List.find?_some (p := fun (e : Clause Nat × Literal Nat) => e.1 == q.2) used)
  have seen := List.mem_of_find?_eq_some used
  have same : e = (q.2,p) := Prod.ext key ret
  exact same ▸ seen

private theorem first_for_total {t : ProfileBank} {sig : Clause Nat} (used : sig ∈ signatures t) :
    ∃ p, firstFor (t,sig) = some p := by
  obtain ⟨e,seen,he⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  unfold firstFor
  cases h : t.find? (fun e => e.1 == sig) with
  | none =>
    exact ((List.find?_eq_none.mp h) e seen (beq_iff_eq.mpr he)).elim
  | some y => exact ⟨y.2,rfl⟩

theorem representatives_subset (q : Role) : representatives q ⊆ q.1.2 := by
  intro p hp
  obtain ⟨sig,_,found⟩ := List.mem_filterMap.mp hp
  obtain ⟨l,used,eq⟩ := List.mem_map.mp (first_for_record found)
  have same : l = p := congrArg Prod.snd eq
  exact same ▸ used

theorem represents {q : Role} {p : Literal Nat} (used : p ∈ q.1.2) :
    ∃ a ∈ representatives q, profile ((q.1.1,q.2),a) = profile ((q.1.1,q.2),p) := by
  let sig := profile ((q.1.1,q.2),p)
  have tagged : (sig,p) ∈ table q := List.mem_map_of_mem used
  have key : sig ∈ signatures (table q) := List.mem_dedup.mpr (List.mem_map_of_mem tagged)
  obtain ⟨r,hr⟩ := first_for_total key
  obtain ⟨a,_,eq⟩ := List.mem_map.mp (first_for_record hr)
  have ident : a = r := congrArg Prod.snd eq
  exact ⟨r,List.mem_filterMap.mpr ⟨sig,key,hr⟩,ident ▸ congrArg Prod.fst eq⟩

theorem representatives_length (q : Role) : (representatives q).length = (signatures (table q)).length := by
  have length (keys : List (Clause Nat)) (sub : keys ⊆ signatures (table q)) :
      (keys.filterMap fun sig => firstFor (table q,sig)).length = keys.length := by
    induction keys with
    | nil => rfl
    | cons key keys ih =>
      obtain ⟨p,hp⟩ := first_for_total (sub List.mem_cons_self)
      simp only [List.filterMap_cons,hp,List.length_cons,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
  exact length _ (fun _ h => h)

theorem profile_eq_iff {t : Table} {xs : Clause Nat} {p r : Literal Nat} :
    profile ((t,xs),p) = profile ((t,xs),r) ↔
      ∀ l ∈ xs,compatibleWith ((t,p),l) = compatibleWith ((t,r),l) := by
  constructor
  · intro eq l used
    apply Bool.eq_iff_iff.mpr
    have both : l ∈ profile ((t,xs),p) ↔ l ∈ profile ((t,xs),r) := by rw [eq]
    simpa only [profile,List.mem_filter,used,true_and] using both
  · exact List.filter_congr

private theorem compat_symm (t : Table) (p l : Literal Nat) :
    compatibleWith ((t,p),l) = compatibleWith ((t,l),p) := by
  simp only [compatibleWith,Bool.and_comm]

private theorem pinned_congr {t : Table} {p r : Literal Nat} {g : CNF Nat}
    (same : ∀ l ∈ g.flatten,compatibleWith ((t,p),l) = compatibleWith ((t,r),l)) :
    WitnessSeparator.pinned ((t,p),g) = WitnessSeparator.pinned ((t,r),g) := by
  unfold WitnessSeparator.pinned
  apply List.map_congr_left
  intro c hc
  exact List.filter_congr (fun l hl => same l (List.mem_flatten.mpr ⟨c,hc,hl⟩))

theorem pair_masks_congr {t : Table} {p a l b : Literal Nat} {g : CNF Nat}
    (left : ∀ x ∈ g.flatten,compatibleWith ((t,p),x) = compatibleWith ((t,a),x))
    (right : ∀ x ∈ g.flatten,compatibleWith ((t,l),x) = compatibleWith ((t,b),x)) :
    WitnessPairSeparator.pairPinned ((t,(p,l)),g) = WitnessPairSeparator.pairPinned ((t,(a,b)),g) := by
  unfold WitnessPairSeparator.pairPinned
  rw [pinned_congr left]
  exact pinned_congr (fun x hx => right x (WitnessSeparator.pinned_flatten ((t,a),g) hx))

private theorem sees_component {gs : List (CNF Nat)} {g : CNF Nat} {x : Literal Nat}
    (hg : g ∈ gs) (hx : x ∈ g.flatten) : x ∈ exterior gs := by
  obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp hx
  exact List.mem_dedup.mpr (List.mem_flatten.mpr ⟨c,List.mem_flatten.mpr ⟨g,hg,hc⟩,hl⟩)

private theorem phase_replay {q : Frame} {p : Pins} (left : p.1 ∈ q.1.2.1) (right : p.2 ∈ q.1.2.2) :
    WitnessPairSeparator.phase ((q.1.1,WitnessPairSeparator.catalog q),p) =
      WitnessSeparator.meetAnswers (q.2.map fun g => WitnessSeparator.localAnswer
        (q.1.1,WitnessPairSeparator.pairPinned ((q.1.1,p),g))) := by
  simp only [WitnessPairSeparator.phase,WitnessPairSeparator.catalog,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro g _
  exact WitnessPairSeparator.memo_read (q := (q.1,g)) (p := p) left right

private theorem join_congr {a b : List (Option Bool)} (m : ∀ x, x ∈ a ↔ x ∈ b) :
    WitnessSeparator.joinAnswers a = WitnessSeparator.joinAnswers b := by
  have hit : a.contains (some true) = b.contains (some true) := Bool.eq_iff_iff.mpr (by
    simp only [List.contains_iff_mem,m])
  have all : (a.all (· == some false)) = (b.all (· == some false)) := Bool.eq_iff_iff.mpr (by
    simp only [List.all_eq_true,m])
  simp only [WitnessSeparator.joinAnswers,hit,all]

theorem answer_eq (q : Frame) : answer q = WitnessPairSeparator.answer q := by
  let t := q.1.1
  let xs := q.1.2.1
  let ys := q.1.2.2
  let out := exterior q.2
  let lr : Role := ((t,xs),ys ++ out)
  let rr : Role := ((t,ys),xs ++ out)
  let q' := reduced q
  have unchanged (p : Pins) (newLeft : p.1 ∈ representatives lr) (newRight : p.2 ∈ representatives rr) :
      WitnessPairSeparator.phase ((t,WitnessPairSeparator.catalog q'),p) =
        WitnessPairSeparator.phase ((t,WitnessPairSeparator.catalog q),p) :=
    (phase_replay (q := q') newLeft newRight).trans
      (phase_replay (q := q) (representatives_subset lr newLeft) (representatives_subset rr newRight)).symm
  unfold answer WitnessPairSeparator.answer
  apply join_congr
  intro v
  simp only [List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hl,hr,gate⟩ := WitnessPairSeparator.admissible_exact.mp hp
    exact ⟨p,WitnessPairSeparator.admissible_exact.mpr
      ⟨representatives_subset lr hl,representatives_subset rr hr,gate⟩,(unchanged p hl hr).symm⟩
  · rintro ⟨⟨p,l⟩,used,rfl⟩
    obtain ⟨hp,hl,gate⟩ := WitnessPairSeparator.admissible_exact.mp used
    obtain ⟨a,ha,eqP⟩ := represents (q := lr) hp
    obtain ⟨b,hb,eqL⟩ := represents (q := rr) hl
    have left := profile_eq_iff.mp eqP
    have right := profile_eq_iff.mp eqL
    have swap : compatibleWith ((t,a),b) = true := calc
      compatibleWith ((t,a),b) = compatibleWith ((t,b),a) := compat_symm t a b
      _ = compatibleWith ((t,l),a) := right a (List.mem_append_left _ (representatives_subset lr ha))
      _ = compatibleWith ((t,a),l) := compat_symm t l a
      _ = compatibleWith ((t,p),l) := left l (List.mem_append_left _ hl)
      _ = true := gate
    have repro : (a,b) ∈ WitnessPairSeparator.admissible q'.1 :=
      WitnessPairSeparator.admissible_exact.mpr ⟨ha,hb,swap⟩
    refine ⟨(a,b),repro,(unchanged (a,b) ha hb).trans ?_⟩
    rw [phase_replay (q := q) (representatives_subset lr ha) (representatives_subset rr hb),
      phase_replay (q := q) hp hl]
    congr 1
    apply List.map_congr_left
    intro g hg
    rw [pair_masks_congr
      (fun x hx => left x (List.mem_append_right _ (sees_component hg hx)))
      (fun x hx => right x (List.mem_append_right _ (sees_component hg hx)))]

theorem test_eq (q : Cut) : test q = WitnessPairSeparator.test q := by
  simp only [test,WitnessPairSeparator.test,withSides,WitnessPairSeparator.withSides,answer_eq]

theorem second_eq (q : Scope × Clause Nat) : second q = WitnessPairSeparator.second q := by
  simp only [second,WitnessPairSeparator.second,test_eq]

theorem sweep_eq (s : Scope) : sweep s = WitnessPairSeparator.sweep s := by
  simp only [sweep,WitnessPairSeparator.sweep,second_eq]

theorem attempt_eq (s : Bool × Setup) : attempt s = WitnessPairSeparator.attempt s := by
  simp only [attempt,WitnessPairSeparator.attempt,sweep_eq]

theorem run_bank_eq (b : Bank) : runBank b = WitnessPairSeparator.runBank b := by
  simp only [runBank,WitnessPairSeparator.runBank,attempt_eq]

theorem run_exact {q : Input} {r : Bool} (found : run q = some r) : r = true ↔ Feasible q := by
  unfold run at found
  simp only [run_bank_eq] at found
  exact WitnessPairSeparator.run_exact found

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessQuotient
