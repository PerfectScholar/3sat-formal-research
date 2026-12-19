import ResidualPhaseChoiceMatchingPivot
import ResidualWideRelativeComponents

/-! The row graph has an edge precisely when two rows can choose incompatible
options. Its independent parts can use different matching pivots. The same
observation also applies after dropping one shared separator row: its
component catalogue is computed before looking at its options. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingComponents

open Cslib.Logic.PL
open BinaryAffine (Lit)
open TwoTerminal (localRows mem_local)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_cover region_closed region_agree)
open WideRelativeCompletion.Components.Answers (mergeAnswers)

abbrev Names := List Nat

def unary (d : Domain) : Clause Nat := [(d.2,true)]

def link (d e : Domain) : Clause Nat := [(d.2,true),(e.2,true)]

def scaffold (s : State) : CNF Nat :=
  s.1.map unary ++ s.1.flatMap fun d =>
    (neighbors s.2 d (others s.1 d)).map (link d)

def components (s : State) : List Names := regions (scaffold s)

def piece (s : State) (ns : Names) : State :=
  (s.1.filter fun d => ns.contains d.2,
    s.2.filter fun e => ns.contains e.1.1 && ns.contains e.2.1)

def dropRow (s : State) (d : Domain) : State := (others s.1 d,s.2)

structure Layout (s : State) (parts : List Names) : Prop where
  cover : ∀ d ∈ s.1, ∃ ns ∈ parts, d.2 ∈ ns
  unique : ∀ {ns ms i}, ns ∈ parts → ms ∈ parts → i ∈ ns → i ∈ ms → ns = ms
  separated : ∀ {ns ms d e}, ns ∈ parts → ms ∈ parts → ns ≠ ms →
    d ∈ s.1 → e ∈ s.1 → d.2 ∈ ns → e.2 ∈ ms →
    ∀ x ∈ d.1, ∀ y ∈ e.1, allowed s.2 (offer d x) (offer e y) = true

def solveParts (s : State) (parts : List Names) : Option Bool :=
  mergeAnswers (parts.map fun ns => MatchingPivot.attempt (piece s ns))

def componentAttempt (s : State) : Option Bool := solveParts s (components s)

def separatorAnswers (s : State) (d : Domain) : List (Option Bool) :=
  let parts := components (dropRow s d)
  d.1.map fun x => solveParts (MatchingPivot.pin s (d,x)) parts

def separator (s : State) (d : Domain) : Option Bool :=
  MatchingPivot.summarize (separatorAnswers s d)

def separatorAttempt (s : State) : Option Bool := s.1.findSome? (separator s)

def attempt (s : State) : Option Bool := (componentAttempt s).orElse (fun _ => separatorAttempt s)

def follow (s : State) : Option Bool :=
  ((attempt s).map Bool.not).orElse (fun _ => MatchingPivot.follow s)

def run (table rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true else follow (start table rows)

theorem piece_mem {s : State} {ns : Names} {d : Domain} :
    d ∈ (piece s ns).1 ↔ d ∈ s.1 ∧ d.2 ∈ ns := by
  simp only [piece,List.mem_filter,List.contains_iff_mem]

theorem piece_unique {s : State} (unique : Unique s) (ns : Names) : Unique (piece s ns) :=
  (List.filter_sublist.map Prod.snd).nodup unique

theorem piece_allowed {s : State} {ns : Names} {a b : Choice} (ha : a.1 ∈ ns) (hb : b.1 ∈ ns) :
    allowed (piece s ns).2 a b = allowed s.2 a b := by
  have sa := List.contains_iff_mem.mpr ha
  have sb := List.contains_iff_mem.mpr hb
  apply Bool.eq_iff_iff.mpr
  simp only [piece,allowed,Bool.and_eq_true,List.contains_iff_mem,List.mem_filter,sa,sb,Bool.and_self,and_true]

theorem row_covered {s : State} {d : Domain} (used : d ∈ s.1) : ∃ ns ∈ components s, d.2 ∈ ns :=
  region_cover (CNF.mem_vars.mpr
    ⟨unary d,List.mem_append_left _ (List.mem_map_of_mem used),true,List.mem_cons_self⟩)

theorem conflict_stays {s : State} {ns : Names} {d e : Domain} (area : ns ∈ components s)
    (hd : d ∈ s.1) (he : e ∈ s.1) (off : d.2 ≠ e.2) (bad : touches s.2 d e = true)
    (inside : d.2 ∈ ns) : e.2 ∈ ns := by
  have used : link d e ∈ scaffold s := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem
      (List.mem_filter.mpr ⟨FunctionalContract.member_others.mpr ⟨he,off.symm⟩,bad⟩)⟩
  have localLink : link d e ∈ localRows (scaffold s) ns :=
    mem_local.mpr ⟨used,(d.2,true),List.mem_cons_self,inside⟩
  exact region_closed area localLink (l := (e.2,true)) (by simp [link])

theorem components_layout (s : State) : Layout s (components s) := by
  refine ⟨fun _ => row_covered,fun h k i j => region_agree h k i j,?_⟩
  intro ns ms d e hns hms apart hd he hin kin x hx y hy
  have different : d.2 ≠ e.2 := fun eq => apart (region_agree hns hms (eq ▸ hin) kin)
  apply Bool.eq_true_of_not_eq_false
  intro blocked
  have bad : touches s.2 d e = true := List.any_eq_true.mpr
    ⟨x,hx,List.any_eq_true.mpr ⟨y,hy,by simp [blocked]⟩⟩
  exact apart (region_agree hns hms (conflict_stays hns hd he different bad hin) kin)

theorem pin_layout {s : State} {d : Domain} {parts : List Names} (plan : Layout (dropRow s d) parts)
    (x : Lit) : Layout (MatchingPivot.pin s (d,x)) parts := by
  have old (r : Domain) (hr : r ∈ (MatchingPivot.pin s (d,x)).1) :
      ∃ t ∈ (dropRow s d).1, MatchingPivot.trim s.2 (d,x) t = r := List.mem_map.mp hr
  refine ⟨?_,plan.unique,?_⟩
  · intro r hr
    obtain ⟨t,used,rfl⟩ := old r hr
    exact plan.cover t used
  · intro ns ms r e hns hms apart hr he hin kin a ha b hb
    obtain ⟨t,tUsed,rfl⟩ := old r hr
    obtain ⟨u,uUsed,rfl⟩ := old e he
    exact plan.separated hns hms apart tUsed uUsed hin kin a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1

theorem components_nodup (s : State) : (components s).Nodup :=
  TwoTerminal.SignedIncidence.Components.discover_nodup _

theorem choice_mass {s : State} (unique : Unique s) {parts : List Names}
    (partDistinct : parts.Nodup) (plan : Layout s parts) :
    (parts.flatMap fun ns => options (piece s ns).1).length = (options s.1).length := by
  let ds := parts.flatMap fun ns => (piece s ns).1
  have uniqueRows : s.1.Nodup := List.Nodup.of_map Prod.snd unique
  have partRows : ds.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => List.filter_sublist.nodup uniqueRows,?_⟩
    apply partDistinct.imp_of_mem
    intro ns ms hns hms apart
    apply List.disjoint_left.mpr
    intro d inside also
    exact apart (plan.unique hns hms (piece_mem.mp inside).2 (piece_mem.mp also).2)
  have perm : List.Perm ds s.1 := (List.perm_ext_iff_of_nodup partRows uniqueRows).mpr (fun d => by
    constructor
    · intro live
      obtain ⟨ns,_,pieceLive⟩ := List.mem_flatMap.mp live
      exact (piece_mem.mp pieceLive).1
    · intro live
      obtain ⟨ns,listed,seen⟩ := plan.cover d live
      exact List.mem_flatMap.mpr ⟨ns,listed,piece_mem.mpr ⟨live,seen⟩⟩)
  simpa only [options,ds,List.flatMap_assoc] using (List.Perm.flatMap_right (fun d => d.1.map (offer d)) perm).length_eq

theorem component_choice_mass {s : State} (unique : Unique s) :
    ((components s).flatMap fun ns => options (piece s ns).1).length = (options s.1).length :=
  choice_mass unique (components_nodup s) (components_layout s)

theorem separator_choice_mass {s : State} (unique : Unique s) (d : Domain) (x : Lit) :
    ((components (dropRow s d)).flatMap fun ns => options (piece (MatchingPivot.pin s (d,x)) ns).1).length =
      (options (MatchingPivot.pin s (d,x)).1).length :=
  choice_mass (MatchingPivot.pin_unique unique _) (components_nodup (dropRow s d))
    (pin_layout (components_layout (dropRow s d)) x)

private theorem pin_choice_count (s : State) (d : Domain) (x : Lit) :
    (options (MatchingPivot.pin s (d,x)).1).length ≤ (options s.1).length := by
  apply List.Sublist.length_le
  change (((others s.1 d).map (MatchingPivot.trim s.2 (d,x))).flatMap
      fun r => r.1.map (offer r)).Sublist (options s.1)
  rw [List.flatMap_map]
  have inside : ((others s.1 d).flatMap ((fun r : Domain => r.1.map (offer r)) ∘ MatchingPivot.trim s.2 (d,x))).Sublist
      ((others s.1 d).flatMap (fun r => r.1.map (offer r))) := by
    apply List.Sublist.flatMap_right
    intro r _
    exact List.filter_sublist.map (offer r)
  exact inside.trans (List.filter_sublist.flatMap (fun r : Domain => r.1.map (offer r)))

/-- Charge every local pin candidate once for each live option of each
separator candidate, including when the search can stop before all scans. -/
def separatorWork (s : State) : Nat :=
  (s.1.flatMap fun d => d.1.map fun x =>
    ((components (dropRow s d)).flatMap fun ns => options (piece (MatchingPivot.pin s (d,x)) ns).1).length).sum

theorem separator_work_bound {s : State} (unique : Unique s) :
    separatorWork s ≤ (options s.1).length ^ 2 := by
  let m := (options s.1).length
  let work := s.1.flatMap fun d => d.1.map fun x =>
    ((components (dropRow s d)).flatMap fun ns => options (piece (MatchingPivot.pin s (d,x)) ns).1).length
  have weight (v : Nat) (used : v ∈ work) : v ≤ m := by
    obtain ⟨d,_,inRow⟩ := List.mem_flatMap.mp used
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp inRow
    rw [separator_choice_mass unique]
    exact pin_choice_count s d x
  have sum (xs : List Nat) (weights : ∀ v ∈ xs, v ≤ m) : xs.sum ≤ xs.length * m := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simpa only [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using
        Nat.add_le_add (weights x List.mem_cons_self) (ih fun v hv => weights v (List.mem_cons_of_mem _ hv))
  have count : work.length = m := by simp [work,m,options,List.length_flatMap]
  simpa only [separatorWork,pow_two,count] using (sum work weight)

theorem layout_exact {s : State} {parts : List Names} (plan : Layout s parts) :
    Model s ↔ ∀ ns ∈ parts, Model (piece s ns) := by
  constructor
  · rintro ⟨a,some,links⟩ ns _
    exact ⟨a,fun _ h => some _ (piece_mem.mp h).1,
      fun _ h _ k diff => (piece_allowed (piece_mem.mp h).2 (piece_mem.mp k).2).trans
        (links _ (piece_mem.mp h).1 _ (piece_mem.mp k).1 diff)⟩
  · intro localModels
    classical
    choose value chosen edges using localModels
    let w (i : Nat) := if h : ∃ ns ∈ parts, i ∈ ns then
      value (Classical.choose h) (Classical.choose_spec h).1 i
      else (0,false)
    have read {ns : Names} (hit : ns ∈ parts) {i : Nat} (there : i ∈ ns) :
        w i = value ns hit i := by
      have some : ∃ ms ∈ parts, i ∈ ms := ⟨ns,hit,there⟩
      have same := plan.unique (Classical.choose_spec some).1 hit (Classical.choose_spec some).2 there
      have pick : (⟨Classical.choose some,(Classical.choose_spec some).1⟩ : {p : Names // p ∈ parts}) =
          ⟨ns,hit⟩ := Subtype.ext same
      unfold w
      rw [dite_eq_left some]
      exact congrArg (fun (part : {p // p ∈ parts}) => value part.1 part.2 i) pick
    refine ⟨w,?_,?_⟩
    · intro d hd
      obtain ⟨ns,hns,inside⟩ := plan.cover d hd
      rw [read hns inside]
      exact chosen ns hns d (piece_mem.mpr ⟨hd,inside⟩)
    · intro d hd e he apart
      obtain ⟨ns,hns,hInside⟩ := plan.cover d hd
      obtain ⟨ms,hms,kInside⟩ := plan.cover e he
      rw [read hns hInside,read hms kInside]
      by_cases same : ns = ms
      · subst ms
        exact (piece_allowed hInside kInside).symm.trans
          (edges ns hns d (piece_mem.mpr ⟨hd,hInside⟩) e (piece_mem.mpr ⟨he,kInside⟩) apart)
      · exact plan.separated hns hms same hd he hInside kInside _
          (chosen ns hns d (piece_mem.mpr ⟨hd,hInside⟩)) _
          (chosen ms hms e (piece_mem.mpr ⟨he,kInside⟩))

theorem solve_parts_exact {s : State} (unique : Unique s) {parts : List Names} (plan : Layout s parts)
    {b : Bool} (hit : solveParts s parts = some b) : b = true ↔ Model s := by
  unfold solveParts mergeAnswers at hit
  split at hit
  · rename_i found
    have bit : b = false := (Option.some.inj hit).symm
    obtain ⟨ns,hns,bad⟩ := List.mem_map.mp (List.contains_iff_mem.mp found)
    have unsat : ¬ Model s := fun m =>
      Bool.false_ne_true ((MatchingPivot.attempt_exact (piece_unique unique ns) bad).mpr
        ((layout_exact plan).mp m ns hns))
    rw [bit]
    exact iff_of_false Bool.false_ne_true unsat
  · split at hit
    · rename_i all
      apply iff_of_true (Option.some.inj hit).symm
      apply (layout_exact plan).mpr
      intro ns hns
      have bit := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hns))
      exact (MatchingPivot.attempt_exact (piece_unique unique ns) bit).mp rfl
    · contradiction

theorem solve_parts_complete {s : State} {parts : List Names}
    (ready : ∀ ns ∈ parts, ∃ b, MatchingPivot.attempt (piece s ns) = some b) :
    ∃ b, solveParts s parts = some b := by
  unfold solveParts mergeAnswers
  split
  · exact ⟨false,rfl⟩
  · rename_i no
    have all : (parts.map fun ns => MatchingPivot.attempt (piece s ns)).all (fun a => a == some true) = true := by
      apply List.all_eq_true.mpr
      intro value present
      obtain ⟨ns,hns,rfl⟩ := List.mem_map.mp present
      obtain ⟨b,hit⟩ := ready ns hns
      cases b with
      | false => exact (no (List.contains_iff_mem.mpr (hit ▸ present))).elim
      | true => simp [hit]
    exact ⟨true,by simp [all]⟩

theorem separator_exact {s : State} (unique : Unique s) {d : Domain} (used : d ∈ s.1)
    {b : Bool} (hit : separator s d = some b) : b = true ↔ Model s := by
  let parts := components (dropRow s d)
  have pinLaw (x : Lit) {a : Bool} (done : solveParts (MatchingPivot.pin s (d,x)) parts = some a) :
      a = true ↔ Model (MatchingPivot.pin s (d,x)) :=
    solve_parts_exact (MatchingPivot.pin_unique unique _) (pin_layout (components_layout _) x) done
  unfold separator MatchingPivot.summarize at hit
  split at hit
  · rename_i yes
    obtain ⟨x,hx,done⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    exact iff_of_true (Option.some.inj hit).symm
      ((MatchingPivot.model_iff_pins unique used).mpr ⟨x,hx,(pinLaw x done).mp rfl⟩)
  · split at hit
    · rename_i all
      have impossible : ¬ Model s := by
        intro model
        obtain ⟨x,hx,pinned⟩ := (MatchingPivot.model_iff_pins unique used).mp model
        have done := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hx))
        exact Bool.false_ne_true ((pinLaw x done).mpr pinned)
      rw [← Option.some.inj hit]
      exact iff_of_false Bool.false_ne_true impossible
    · contradiction

theorem separator_complete {s : State} {d : Domain}
    (ready : ∀ x ∈ d.1, ∀ ns ∈ components (dropRow s d), ∃ b,
      MatchingPivot.attempt (piece (MatchingPivot.pin s (d,x)) ns) = some b) :
    ∃ b, separator s d = some b := by
  unfold separator MatchingPivot.summarize
  split
  · exact ⟨true,rfl⟩
  · rename_i no
    have all : (separatorAnswers s d).all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro value listed
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp listed
      obtain ⟨b,hit⟩ := solve_parts_complete (ready x hx)
      cases b with
      | true => exact (no (List.contains_iff_mem.mpr (hit ▸ listed))).elim
      | false => simp [hit]
    exact ⟨false,by simp [all]⟩

theorem separator_attempt_complete {s : State} {d : Domain} (used : d ∈ s.1)
    (ready : ∀ x ∈ d.1, ∀ ns ∈ components (dropRow s d), ∃ b,
      MatchingPivot.attempt (piece (MatchingPivot.pin s (d,x)) ns) = some b) :
    ∃ b, separatorAttempt s = some b := by
  cases h : separatorAttempt s with
  | some b => exact ⟨b,rfl⟩
  | none =>
    obtain ⟨b,hit⟩ := separator_complete ready
    have no : separator s d = none := List.findSome?_eq_none_iff.mp h d used
    cases hit.symm.trans no

theorem attempt_exact {s : State} (unique : Unique s) {b : Bool}
    (hit : attempt s = some b) : b = true ↔ Model s := by
  cases prior : componentAttempt s with
  | some bit =>
    have eq : bit = b := by simpa [attempt,prior] using hit
    exact solve_parts_exact unique (components_layout s) (prior.trans (congrArg Option.some eq))
  | none =>
    have done : separatorAttempt s = some b := by simpa [attempt,prior] using hit
    obtain ⟨d,hd,localHit⟩ := List.exists_of_findSome?_eq_some done
    exact separator_exact unique hd localHit

theorem attempt_of_separator {s : State} (unique : Unique s) {d : Domain} (used : d ∈ s.1)
    {b : Bool} (hit : separator s d = some b) : attempt s = some b := by
  have law := separator_exact unique used hit
  cases prior : componentAttempt s with
  | some bit =>
    have exactPrior := solve_parts_exact unique (components_layout s)
      (show solveParts s (components s) = some bit from prior)
    have equal : bit = b := Bool.eq_iff_iff.mpr (exactPrior.trans law.symm)
    simp [attempt,prior,equal]
  | none =>
    cases scan : separatorAttempt s with
    | none =>
      have no : separator s d = none := List.findSome?_eq_none_iff.mp scan d used
      cases hit.symm.trans no
    | some bit =>
      obtain ⟨e,he,found⟩ := List.exists_of_findSome?_eq_some scan
      have equal : bit = b := Bool.eq_iff_iff.mpr ((separator_exact unique he found).trans law.symm)
      simp [attempt,prior,scan,equal]

theorem follow_exact {s : State} (unique : Unique s) {b : Bool}
    (hit : follow s = some b) : b = true ↔ ¬ Model s := by
  cases test : attempt s with
  | none => exact MatchingPivot.follow_exact unique (by simpa [follow,test] using hit)
  | some bit =>
    have eq : (Bool.not bit) = b := by
      unfold follow at hit
      rw [test] at hit
      exact Option.some.inj hit
    rw [← eq]
    cases bit
    · exact iff_of_true rfl (fun m => Bool.false_ne_true ((attempt_exact unique test).mpr m))
    · exact iff_of_false Bool.false_ne_true (fun no => no ((attempt_exact unique test).mp rfl))

theorem run_exact {base : CNF Nat} (width : ∀ r ∈ base,r.length ≤ 2)
    {ns : Clause Nat} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped ns rows) {b : Bool}
    (hit : run (BinaryAffine.summary base ns) rows = some b) :
    b = true ↔ ¬ ChoiceLeaf.Models base rows := by
  let table := BinaryAffine.summary base ns
  have no := BinaryAffine.summary_blocks_iff width (names := ns) (pins := []) (by simp)
  have yes := ChoicePath.unblocked_iff width (names := ns) (pins := []) (by simp)
  by_cases blocked : BinaryAffine.blocked table [] = true
  · have eq : b = true := by simpa [run,table,blocked] using hit.symm
    have unsat : ¬ ChoiceLeaf.Models base rows := fun ⟨a,core,_⟩ =>
      no.mp blocked ⟨a,core,by simp [BoundaryStates.Fits]⟩
    exact ⟨fun _ => unsat,fun _ => eq⟩
  · obtain ⟨a,core,_⟩ := yes.mp (Bool.eq_false_iff.mpr blocked)
    have done : follow (start table rows) = some b := by
      change (if BinaryAffine.blocked table [] then some true else follow (start table rows)) = some b at hit
      rwa [ite_eq_right blocked] at hit
    exact (follow_exact (start_unique table rows) done).trans (not_congr (start_exact width ⟨a,core⟩ scope))

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingComponents
