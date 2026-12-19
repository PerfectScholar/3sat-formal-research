import ResidualColourPaletteBoundaryGateWitnessComponents

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSeparator

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Table Scope Setup)
open WitnessSplit (Covered Separate)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

abbrev Condition := (Table × Literal Nat) × CNF Nat
abbrev Memo := List (CNF Nat × Option Bool)
abbrev Side := (Table × Clause Nat) × CNF Nat
abbrev Split := (Table × Clause Nat) × List (CNF Nat)
abbrev Catalog := List (CNF Nat × Memo)

def compatibleWith (q : (Table × Literal Nat) × Literal Nat) : Bool :=
  Support.allowedPair q.1.1 q.1.2 q.2 && Support.allowedPair q.1.1 q.2 q.1.2

def pinned (q : Condition) : CNF Nat :=
  q.2.map fun c => c.filter fun l => compatibleWith (q.1,l)

def remaining (s : Scope × Clause Nat) : CNF Nat :=
  s.1.2.filter fun c => !(c == s.2)

def sides (s : Scope × Clause Nat) : List (CNF Nat) :=
  WitnessSplit.components (s.1.1,remaining s)

def localAnswer (s : Scope) : Option Bool :=
  if s.2.contains [] then some false
  else if Witness.anySeed (WitnessSplit.localSetup s) then some true else none

def keys (q : Side) : List (CNF Nat) :=
  (q.1.2.map fun l => pinned ((q.1.1,l),q.2)).dedup

def memo (q : Side) : Memo := (keys q).map fun g => (g,localAnswer (q.1.1,g))

def readAnswer (q : Memo × CNF Nat) : Option Bool :=
  ((q.1.find? fun e => e.1 == q.2).map Prod.snd).getD none

def catalog (q : Split) : Catalog := q.2.map fun g => (g,memo (q.1,g))

def meetAnswers (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some false) then some false
  else if xs.all (· == some true) then some true else none

def joinAnswers (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some true) then some true
  else if xs.all (· == some false) then some false else none

def phaseAnswer (q : (Table × Catalog) × Literal Nat) : Option Bool :=
  meetAnswers (q.1.2.map fun e => readAnswer (e.2,pinned ((q.1.1,q.2),e.1)))

def splitAnswer (q : Split) : Option Bool :=
  let stored := catalog q
  joinAnswers (q.1.2.map fun p => phaseAnswer ((q.1.1,stored),p))

def test (q : Scope × Clause Nat) : Option Bool :=
  let gs := sides q
  if 2 ≤ gs.length then splitAnswer ((q.1.1,q.2),gs) else none

def sweep (s : Scope) : Option Bool := s.2.findSome? fun c => test (s,c)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else sweep (q.2.1.1,WitnessSplit.trim q.2.1)

def runBank (b : Bank) : Option Bool :=
  (attempt (WitnessSplit.prepare b.flatten)).orElse fun _ => WitnessSplit.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

theorem pinned_flatten (q : Condition) : (pinned q).flatten ⊆ q.2.flatten := by
  intro l hl
  obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  exact List.mem_flatten.mpr ⟨c,hc,(List.mem_filter.mp used).1⟩

private theorem its_side {s : Scope} {pivot r : Clause Nat} {g : CNF Nat}
    (hg : g ∈ sides (s,pivot)) (hr : r ∈ g) : r ∈ remaining (s,pivot) :=
  (WitnessSplit.components_cover ..).mp (List.mem_flatten.mpr ⟨g,hg,hr⟩)

theorem filtered_separation {t : Table} {p : Literal Nat} {gs : List (CNF Nat)}
    (apart : gs.Pairwise (Separate t)) :
    (gs.map fun g => pinned ((t,p),g)).Pairwise (Separate t) :=
  List.pairwise_map.mpr (apart.imp fun h _ hx _ hy => h _ (pinned_flatten _ hx) _ (pinned_flatten _ hy))

theorem separator_exact {s : Scope} {c : Clause Nat} (root : c ∈ s.2) :
    Covered s.1 s.2 ↔
      ∃ p ∈ c, Support.allowedPair s.1 p p = true ∧
        ∀ g ∈ sides (s,c), Covered s.1 (pinned ((s.1,p),g)) := by
  constructor
  · rintro ⟨ps,_,good,cover⟩
    obtain ⟨p,inRoot,pSelected⟩ := cover c root
    have pairs := (Witness.clique_exact _).mp good
    refine ⟨p,inRoot,pairs p pSelected p pSelected,?_⟩
    intro g hg
    let filtered := pinned ((s.1,p),g)
    let qs := ps.filter filtered.flatten.contains
    have inside {q : Literal Nat} (h : q ∈ qs) : q ∈ filtered.flatten :=
      List.contains_iff_mem.mp (List.mem_filter.mp h).2
    refine ⟨qs,(fun _ h => inside h), (Witness.clique_exact _).mpr ?_,?_⟩
    · exact fun q hq r hr => pairs q (List.mem_filter.mp hq).1 r (List.mem_filter.mp hr).1
    · intro r hr
      obtain ⟨before,hb,rfl⟩ := List.mem_map.mp hr
      have inAll := (List.mem_filter.mp (its_side hg hb)).1
      obtain ⟨l,hl,selected⟩ := cover before inAll
      have fit : compatibleWith ((s.1,p),l) = true :=
        Bool.and_eq_true_iff.mpr ⟨pairs p pSelected l selected,pairs l selected p pSelected⟩
      have avail : l ∈ before.filter (fun l => compatibleWith ((s.1,p),l)) := List.mem_filter.mpr ⟨hl,fit⟩
      exact ⟨l,avail,List.mem_filter.mpr ⟨selected,List.contains_iff_mem.mpr (List.mem_flatten.mpr ⟨_,hr,avail⟩)⟩⟩
  · rintro ⟨p,seen,ok,each⟩
    let gs := sides (s,c)
    let fixed := gs.map fun g => pinned ((s.1,p),g)
    have apart : fixed.Pairwise (Separate s.1) :=
      filtered_separation (WitnessSplit.components_separate (s.1,remaining (s,c)))
    have solved : ∀ g ∈ fixed, Covered s.1 g := by
      intro g hg
      obtain ⟨before,hb,rfl⟩ := List.mem_map.mp hg
      exact each before hb
    obtain ⟨ps,inPin,good,cover⟩ := WitnessSplit.covered_join apart solved
    have unroll {l : Literal Nat} (used : l ∈ ps) :
        l ∈ s.2.flatten ∧ compatibleWith ((s.1,p),l) = true := by
      obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp (inPin used)
      obtain ⟨g,hg,atG⟩ := List.mem_flatten.mp hr
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
      obtain ⟨before,atB,rfl⟩ := List.mem_map.mp atG
      obtain ⟨original,flag⟩ := List.mem_filter.mp hl
      exact ⟨List.mem_flatten.mpr ⟨before,(List.mem_filter.mp (its_side hb atB)).1,original⟩,flag⟩
    refine ⟨p :: ps,List.cons_subset.mpr ⟨List.mem_flatten.mpr ⟨c,root,seen⟩,fun _ h => (unroll h).1⟩,?_,?_⟩
    · apply (Witness.clique_exact _).mpr
      intro x hx y hy
      change x ∈ p :: ps at hx
      change y ∈ p :: ps at hy
      rcases List.mem_cons.mp hx with eqx | hx <;> rcases List.mem_cons.mp hy with eqy | hy
      · simpa only [eqx,eqy] using ok
      · simpa only [eqx] using (Bool.and_eq_true_iff.mp (unroll hy).2).1
      · simpa only [eqy] using (Bool.and_eq_true_iff.mp (unroll hx).2).2
      · exact (Witness.clique_exact _).mp good x hx y hy
    · intro r hr
      by_cases same : r = c
      · exact ⟨p,same.symm ▸ seen,List.mem_cons_self⟩
      · have keep : r ∈ remaining (s,c) := List.mem_filter.mpr ⟨hr,by simp [same]⟩
        have on := (WitnessSplit.components_cover (s.1,remaining (s,c)) r).mpr keep
        obtain ⟨g,hg,inG⟩ := List.mem_flatten.mp on
        have inFixed : r.filter (fun l => compatibleWith ((s.1,p),l)) ∈ fixed.flatten :=
          List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hg,List.mem_map_of_mem inG⟩
        obtain ⟨l,hl,chosen⟩ := cover _ inFixed
        exact ⟨l,(List.mem_filter.mp hl).1,List.mem_cons_of_mem _ chosen⟩

theorem keys_length (q : Side) : (keys q).length ≤ q.1.2.length := by
  simpa [keys] using (List.dedup_sublist (q.1.2.map fun p => pinned ((q.1.1,p),q.2))).length_le

theorem memo_read {q : Side} {p : Literal Nat} (used : p ∈ q.1.2) :
    readAnswer (memo q,pinned ((q.1.1,p),q.2)) = localAnswer (q.1.1,pinned ((q.1.1,p),q.2)) := by
  let key := pinned ((q.1.1,p),q.2)
  have asked : key ∈ keys q := List.mem_dedup.mpr (List.mem_map_of_mem used)
  cases hit : (memo q).find? (fun e => e.1 == key) with
  | none =>
    have found := List.mem_map_of_mem (f := fun g => (g,localAnswer (q.1.1,g))) asked
    exact (List.find?_eq_none.mp hit _ found (beq_self_eq_true _)).elim
  | some e =>
    have check : (e.1 == key) = true := List.find?_some (p := fun d : CNF Nat × Option Bool => d.1 == key) hit
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    have same : g = key := beq_iff_eq.mp check
    change ((Option.map Prod.snd ((memo q).find? fun e => e.1 == key)).getD none) = _
    rw [hit]
    exact congrArg (fun g => localAnswer (q.1.1,g)) same

theorem local_answer_exact {s : Scope} {b : Bool} (hit : localAnswer s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  unfold localAnswer at hit
  split at hit
  · rename_i empty
    cases hit
    refine ⟨Bool.noConfusion,?_⟩
    rintro ⟨ps,_,_,choices⟩
    obtain ⟨p,hp,_⟩ := choices [] (List.contains_iff_mem.mp empty)
    exact (List.not_mem_nil hp).elim
  · split at hit
    · rename_i yes
      cases hit
      have lifts : WitnessSplit.localYes (((s.1,s.2),[]),s.2) = true := yes
      exact ⟨fun _ => WitnessSplit.local_yes_covers lifts,fun _ => rfl⟩
    · cases hit

theorem meet_true {xs : List (Option Bool)} (h : meetAnswers xs = some true) :
    ∀ x ∈ xs,x = some true := by
  unfold meetAnswers at h
  split at h
  · cases h
  · split at h
    · rename_i all
      exact fun _ hx => beq_iff_eq.mp (List.all_eq_true.mp all _ hx)
    · cases h

theorem meet_false {xs : List (Option Bool)} (h : meetAnswers xs = some false) : some false ∈ xs := by
  unfold meetAnswers at h
  split at h
  · rename_i yes
    exact List.contains_iff_mem.mp yes
  · split at h <;> cases h

theorem join_true {xs : List (Option Bool)} (h : joinAnswers xs = some true) : some true ∈ xs := by
  unfold joinAnswers at h
  split at h
  · rename_i yes
    exact List.contains_iff_mem.mp yes
  · split at h <;> cases h

theorem join_false {xs : List (Option Bool)} (h : joinAnswers xs = some false) :
    ∀ x ∈ xs,x = some false := by
  unfold joinAnswers at h
  split at h
  · cases h
  · split at h
    · rename_i all
      exact fun _ hx => beq_iff_eq.mp (List.all_eq_true.mp all _ hx)
    · cases h

private theorem phase_exact {q : Split} {p : Literal Nat} {b : Bool} (used : p ∈ q.1.2)
    (hit : phaseAnswer ((q.1.1,catalog q),p) = some b) :
    b = true ↔ ∀ g ∈ q.2,Covered q.1.1 (pinned ((q.1.1,p),g)) := by
  let answers := (catalog q).map fun e => readAnswer (e.2,pinned ((q.1.1,p),e.1))
  have verified : meetAnswers answers = some b := hit
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    intro each
    obtain ⟨e,seen,result⟩ := List.mem_map.mp (meet_false verified)
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp seen
    have bad : localAnswer (q.1.1,pinned ((q.1.1,p),g)) = some false :=
      (memo_read (q := (q.1,g)) used).symm.trans result
    exact Bool.noConfusion ((local_answer_exact bad).mpr (each g hg))
  · refine ⟨fun _ => ?_,fun _ => rfl⟩
    intro g hg
    have one := List.mem_map_of_mem (f := fun g => (g,memo (q.1,g))) hg
    have reply := meet_true verified _ (List.mem_map_of_mem one)
    have good : localAnswer (q.1.1,pinned ((q.1.1,p),g)) = some true :=
      (memo_read (q := (q.1,g)) used).symm.trans reply
    exact (local_answer_exact good).mp rfl

theorem split_answer_exact {s : Scope} {c : Clause Nat} {b : Bool} (used : c ∈ s.2)
    (valid : ∀ p ∈ c, Support.allowedPair s.1 p p = true)
    (hit : splitAnswer ((s.1,c),sides (s,c)) = some b) : b = true ↔ Covered s.1 s.2 := by
  let q := ((s.1,c),sides (s,c))
  let choices := c.map fun p => phaseAnswer ((s.1,catalog q),p)
  have known : joinAnswers choices = some b := hit
  rw [separator_exact used]
  cases b
  · refine ⟨Bool.noConfusion,?_⟩
    rintro ⟨p,hp,_,possible⟩
    have bad := join_false known _ (List.mem_map_of_mem hp)
    exact Bool.noConfusion ((phase_exact (q := q) hp bad).mpr possible)
  · obtain ⟨p,hp,good⟩ := List.mem_map.mp (join_true known)
    exact ⟨fun _ => ⟨p,hp,valid p hp,(phase_exact (q := q) hp good).mp rfl⟩,fun _ => rfl⟩

private theorem cover_rows_exact {t : Table} {xs ys : CNF Nat}
    (same : ∀ r : Clause Nat,r ∈ xs ↔ r ∈ ys) : Covered t xs ↔ Covered t ys := by
  have letters : ∀ l : Literal Nat,l ∈ xs.flatten ↔ l ∈ ys.flatten := by
    intro l
    simp only [List.mem_flatten,same]
  exact ⟨fun ⟨ps,sub,valid,covers⟩ => ⟨ps,fun _ h => (letters _).mp (sub h),valid,fun r hr => covers r ((same _).mpr hr)⟩,
    fun ⟨ps,sub,valid,covers⟩ => ⟨ps,fun _ h => (letters _).mpr (sub h),valid,fun r hr => covers r ((same _).mp hr)⟩⟩

theorem live_cover_exact {f : CNF Nat} (live : (Cones.board f).Satisfiable) :
    Covered (Support.setup f).1.1 (WitnessSplit.trim (Support.setup f).1) ↔ f.Satisfiable := by
  let s : Scope := ((Support.setup f).1.1,WitnessSplit.trim (Support.setup f).1)
  have shape := cover_rows_exact (t := s.1) (WitnessSplit.components_cover s)
  constructor
  · intro ready
    obtain ⟨ps,sub,valid,cover⟩ := shape.mpr ready
    apply (WitnessSplit.decomposition_exact f).mpr
    refine ⟨live,?_⟩
    intro g hg
    let qs := ps.filter g.flatten.contains
    have part {l : Literal Nat} (hl : l ∈ qs) := List.mem_filter.mp hl
    exact ⟨qs, (fun _ hl => List.contains_iff_mem.mp (part hl).2),
      (Witness.clique_exact _).mpr (fun p hp q hq => (Witness.clique_exact _).mp valid p (part hp).1 q (part hq).1),
      fun r hr => by
        obtain ⟨p,hp,used⟩ := cover r (List.mem_flatten.mpr ⟨g,hg,hr⟩)
        exact ⟨p,hp,List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr (List.mem_flatten.mpr ⟨r,hr,hp⟩)⟩⟩⟩
  · intro satisfiable
    exact shape.mp (WitnessSplit.covered_join (WitnessSplit.components_separate s)
      ((WitnessSplit.decomposition_exact f).mp satisfiable).2)

theorem board_flag (f : CNF Nat) : (WitnessSplit.prepare f).1 = true ↔ ¬ (Cones.board f).Satisfiable :=
  GuardImplicationTable.conflict_exact (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  unfold attempt at hit
  split at hit
  · rename_i no
    cases hit
    exact ⟨Bool.noConfusion,fun yes => ((board_flag f).mp no)
      ((WitnessSplit.decomposition_exact f).mp yes).1 |>.elim⟩
  · rename_i yes
    obtain ⟨r,used,detail⟩ := List.exists_of_findSome?_eq_some hit
    unfold test at detail
    dsimp only at detail
    split at detail
    · have viable : ∀ p ∈ r, Support.allowedPair (Support.setup f).1.1 p p = true := by
        intro p hp
        obtain ⟨original,_,rfl⟩ := List.mem_map.mp used
        exact (List.mem_filter.mp hp).2
      exact (split_answer_exact used viable detail).trans (live_cover_exact
        (not_not.mp (fun h => yes ((board_flag f).mpr h))))
    · cases detail

theorem run_bank_exact {b : Bank} {r : Bool} (found : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases h : attempt (WitnessSplit.prepare b.flatten) with
  | none => exact WitnessSplit.run_bank_exact (by simpa [runBank,h] using found)
  | some v =>
    have eq : v = r := by simpa [runBank,h] using found
    exact eq ▸ attempt_exact h

theorem run_exact {q : Input} {r : Bool} (found : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,hs,hit⟩ := Option.bind_eq_some_iff.mp found
  exact (run_bank_exact hit).trans (Leaves.compile_exact hs)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSeparator
