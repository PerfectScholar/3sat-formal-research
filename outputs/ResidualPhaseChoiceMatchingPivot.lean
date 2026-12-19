import ResidualSemanticSupportChoiceMatching
import ResidualPhaseChoiceTripleExtension

/-! A single choice row can separate several otherwise matchable systems.
Pin one option of that row by filtering the other domains, and re-use the
exact class matcher on the same relation. No recursive branching is used. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot

open Cslib.Logic.PL
open BinaryAffine (Lit)
open CanonicalResidual.SemanticSupport

abbrev Tag := SemanticSupport.ChoiceMatching.Tag
abbrev Lists := SemanticSupport.ChoiceMatching.Lists
abbrev Pin := Domain × Lit

def checked (s : State) : Option Lists :=
  let ts := ChoiceMatching.Relations.tags (allowed s.2) (options s.1)
  if ChoiceMatching.Relations.verified (allowed s.2) ts then
    some (ChoiceMatching.lists ts s.1)
  else none

def matchAttempt (s : State) : Option Bool := (checked s).map ChoiceMatching.decideMatch

private theorem row_colors {s : State} (unique : Unique s) {d : Domain} (used : d ∈ s.1) {c : Choice} :
    let pool := options s.1
    let tag := ChoiceMatching.Relations.tags (allowed s.2) pool
    c ∈ ChoiceMatching.rowColors tag d ↔
      ∃ x ∈ d.1, ChoiceMatching.Relations.label (allowed s.2) pool (offer d x) = c := by
  simp only [ChoiceMatching.rowColors,List.mem_map,List.mem_filter,ChoiceMatching.Relations.tags]
  constructor
  · rintro ⟨t,⟨listed,id⟩,same⟩
    obtain ⟨p,seen,rfl⟩ := listed
    obtain ⟨r,live,found⟩ := List.mem_flatMap.mp seen
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp found
    have eq : r = d := eq_of_id unique live used (beq_iff_eq.mp id)
    subst r
    exact ⟨x,hx,same⟩
  · rintro ⟨x,hx,rfl⟩
    let a := offer d x
    refine ⟨(a,ChoiceMatching.Relations.label (allowed s.2) (options s.1) a),⟨?_,?_⟩,rfl⟩
    · exact ⟨a,offer_mem used hx,rfl⟩
    · simp [a,offer]

theorem model_iff_matching {s : State} (unique : Unique s) :
    let pool := options s.1
    let ts := ChoiceMatching.Relations.tags (allowed s.2) pool
    ChoiceMatching.Relations.verified (allowed s.2) ts = true →
      (Model s ↔ ChoiceMatching.Matchable (ChoiceMatching.lists ts s.1)) := by
  intro pool ts good
  let label := ChoiceMatching.Relations.label (allowed s.2) pool
  let ds := ChoiceMatching.lists ts s.1
  have size : ds.length = s.1.length := by simp [ds,ChoiceMatching.lists]
  let row (i : Fin s.1.length) : Domain := s.1[i.val]
  have listed (i : Fin s.1.length) : row i ∈ s.1 := List.getElem_mem ..
  have idsOn {i j : Fin s.1.length} (same : (row i).2 = (row j).2) : i = j := by
    apply Fin.ext
    apply (List.Nodup.getElem_inj_iff unique (hi := by simp) (hj := by simp)).mp
    simpa [row,List.getElem_map] using same
  have represented (d : Domain) (hd : d ∈ s.1) : ∃ i : Fin s.1.length, row i = d := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hd
    exact ⟨⟨i,hi⟩,rfl⟩
  have colors (i : Fin s.1.length) (c : Choice) :
      c ∈ ds[(Fin.cast size.symm i).val] ↔ ∃ x ∈ (row i).1, label (offer (row i) x) = c := by
    change c ∈ ds[i.val]'(size.symm ▸ i.isLt) ↔ _
    have read : ds[i.val]'(size.symm ▸ i.isLt) = ChoiceMatching.rowColors ts (row i) := by
      simp only [ds,ChoiceMatching.lists,List.getElem_map,row]
    rw [read]
    exact row_colors unique (listed i)
  have law {d e : Domain} (hd : d ∈ s.1) (he : e ∈ s.1) {x y : Lit}
      (dx : x ∈ d.1) (ey : y ∈ e.1) (apart : d.2 ≠ e.2) :
      allowed s.2 (offer d x) (offer e y) = true ↔ label (offer d x) ≠ label (offer e y) := by
    rw [(ChoiceMatching.Relations.verified_iff ..).mp good _ (offer_mem hd dx) _ (offer_mem he ey) apart]
    simp only [decide_eq_true_eq,label]
  constructor
  · rintro ⟨w,fit,links⟩
    let select (i : Fin ds.length) := label (offer (row (Fin.cast size i)) (w (row (Fin.cast size i)).2))
    refine ⟨select,?_,?_⟩
    · intro i j eq
      by_contra different
      let p := Fin.cast size i
      let q := Fin.cast size j
      have diff : (row p).2 ≠ (row q).2 := fun same =>
        different (Fin.ext (congrArg (fun j : Fin s.1.length => j.val) (idsOn same)))
      exact ((law (listed p) (listed q) (fit _ (listed p)) (fit _ (listed q)) diff).mp
        (links _ (listed p) _ (listed q) diff)) eq
    · intro i
      let j := Fin.cast size i
      exact (colors j _).mpr ⟨w (row j).2,fit _ (listed j),rfl⟩
  · rintro ⟨chosen,distinct,allowedColors⟩
    have witnesses (i : Fin s.1.length) :
        ∃ x ∈ (row i).1, label (offer (row i) x) = chosen (Fin.cast size.symm i) :=
      (colors i _).mp (allowedColors (Fin.cast size.symm i))
    choose selection fits labels using witnesses
    classical
    let w (i : Nat) := if h : ∃ j, (row j).2 = i then selection (Classical.choose h) else (0,false)
    have read (i : Fin s.1.length) : w (row i).2 = selection i := by
      have h : ∃ j, (row j).2 = (row i).2 := ⟨i,rfl⟩
      simpa only [w,dite_eq_left h] using congrArg selection (idsOn (Classical.choose_spec h))
    refine ⟨w,?_,?_⟩
    · intro d hd
      obtain ⟨i,rfl⟩ := represented d hd
      rw [read]
      exact fits i
    · intro d hd e he apart
      obtain ⟨i,rfl⟩ := represented d hd
      obtain ⟨j,rfl⟩ := represented e he
      rw [read,read]
      apply (law hd he (fits i) (fits j) apart).mpr
      rw [labels i,labels j]
      exact fun same => apart (congrArg (fun k : Fin ds.length => (row (Fin.cast size k)).2) (distinct same))

theorem match_attempt_exact {s : State} (unique : Unique s) {b : Bool}
    (hit : matchAttempt s = some b) : b = true ↔ Model s := by
  let ts := ChoiceMatching.Relations.tags (allowed s.2) (options s.1)
  by_cases ready : ChoiceMatching.Relations.verified (allowed s.2) ts = true
  · have bit : ChoiceMatching.decideMatch (ChoiceMatching.lists ts s.1) = b := by
      simpa [matchAttempt,checked,ts,ready] using hit
    rw [← bit,ChoiceMatching.decideMatch_exact]
    exact (model_iff_matching unique ready).symm
  · simp [matchAttempt,checked,ts,ready] at hit

theorem match_attempt_complete {s : State} (shape : ∃ color,
    ChoiceMatching.Relations.Scheme (allowed s.2) (options s.1) color) :
    ∃ b, matchAttempt s = some b := by
  obtain ⟨color,scheme⟩ := shape
  have ready := ChoiceMatching.Relations.discovers_scheme scheme
  let ts := ChoiceMatching.Relations.tags (allowed s.2) (options s.1)
  exact ⟨ChoiceMatching.decideMatch (ChoiceMatching.lists ts s.1),by simp [matchAttempt,checked,ready,ts]⟩

theorem match_attempt_characterization (s : State) :
    (∃ b, matchAttempt s = some b) ↔ ∃ color,
      ChoiceMatching.Relations.Scheme (allowed s.2) (options s.1) color := by
  refine ⟨?_ ,match_attempt_complete⟩
  rintro ⟨b,hit⟩
  let pool := options s.1
  let ts := ChoiceMatching.Relations.tags (allowed s.2) pool
  by_cases good : ChoiceMatching.Relations.verified (allowed s.2) ts = true
  · exact ⟨_,(ChoiceMatching.Relations.verified_iff (allowed s.2) pool).mp good⟩
  · simp [matchAttempt,checked,pool,ts,good] at hit

def triangle (s : State) (a b c : Choice) : Bool :=
  let pool := options s.1
  pool.contains a && pool.contains b && pool.contains c &&
    (a.1 != b.1) && (b.1 != c.1) && (a.1 != c.1) &&
    !allowed s.2 a b && !allowed s.2 b c && allowed s.2 a c

theorem triangle_excludes_scheme {s : State} {a b c : Choice} (bad : triangle s a b c = true) :
    ¬ ∃ color, ChoiceMatching.Relations.Scheme (allowed s.2) (options s.1) color := by
  rintro ⟨color,law⟩
  simp only [triangle,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,Bool.not_eq_true',and_assoc] at bad
  obtain ⟨ha,hb,hc,ab,bc,ac,denyAB,denyBC,allowAC⟩ := bad
  have sameAB : color a = color b := by
    by_contra different
    exact Bool.false_ne_true (denyAB.symm.trans ((law a ha b hb ab).trans (decide_eq_true different)))
  have sameBC : color b = color c := by
    by_contra different
    exact Bool.false_ne_true (denyBC.symm.trans ((law b hb c hc bc).trans (decide_eq_true different)))
  have no : allowed s.2 a c = false := (law a ha c hc ac).trans (by simp [sameAB.trans sameBC])
  exact Bool.false_ne_true (no.symm.trans allowAC)

theorem triangle_forces_decline {s : State} {a b c : Choice} (bad : triangle s a b c = true) :
    matchAttempt s = none := by
  cases result : matchAttempt s with
  | none => rfl
  | some b => exact (triangle_excludes_scheme bad ((match_attempt_characterization s).mp ⟨b,result⟩)).elim

def trim (rel : Relation) (p : Pin) (d : Domain) : Domain :=
  (d.1.filter fun x => allowed rel (offer p.1 p.2) (offer d x),d.2)

def pin (s : State) (p : Pin) : State :=
  ((others s.1 p.1).map (trim s.2 p),s.2)

def branchAnswers (s : State) (d : Domain) : List (Option Bool) :=
  d.1.map fun x => matchAttempt (pin s (d,x))

theorem branch_budget (s : State) :
    (s.1.flatMap (branchAnswers s)).length = (options s.1).length := by
  simp [branchAnswers,options,List.length_flatMap]

def summarize (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some true) then some true
  else if answers.all (· == some false) then some false else none

def split (s : State) (d : Domain) : Option Bool := summarize (branchAnswers s d)

def pivotAttempt (s : State) : Option Bool := s.1.findSome? (split s)

def attempt (s : State) : Option Bool := (matchAttempt s).orElse (fun _ => pivotAttempt s)

def follow (s : State) : Option Bool :=
  ((attempt s).map Bool.not).orElse (fun _ => TripleExtension.follow s)

def run (table rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked table [] then some true else follow (start table rows)

theorem pin_unique {s : State} (unique : Unique s) (p : Pin) : Unique (pin s p) := by
  change (((others s.1 p.1).map (trim s.2 p)).map Prod.snd).Nodup
  rw [List.map_map]
  exact ((List.filter_sublist (l := s.1)).map Prod.snd).nodup unique

theorem pin_options_subset (s : State) (d : Domain) (x : Lit) :
    options (pin s (d,x)).1 ⊆ options (others s.1 d) := by
  intro a live
  obtain ⟨r,hr,offered⟩ := List.mem_flatMap.mp live
  change r ∈ (others s.1 d).map (trim s.2 (d,x)) at hr
  obtain ⟨r,remaining,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp offered
  exact offer_mem remaining (List.mem_filter.mp hy).1

theorem pin_inherits_scheme {s : State} {d : Domain} {color : Choice → Choice}
    (common : ChoiceMatching.Relations.Scheme (allowed s.2) (options (others s.1 d)) color) (x : Lit) :
    ChoiceMatching.Relations.Scheme (allowed (pin s (d,x)).2) (options (pin s (d,x)).1) color :=
  fun a ha b hb apart => common a (pin_options_subset s d x ha) b (pin_options_subset s d x hb) apart

theorem model_iff_pins {s : State} (unique : Unique s) {d : Domain} (used : d ∈ s.1) :
    Model s ↔ ∃ x ∈ d.1, Model (pin s (d,x)) := by
  constructor
  · rintro ⟨w,entries,links⟩
    refine ⟨w d.2,entries d used,w,?_,?_⟩
    · intro r hr
      change r ∈ (others s.1 d).map (trim s.2 (d,w d.2)) at hr
      obtain ⟨p,present,rfl⟩ := List.mem_map.mp hr
      obtain ⟨inside,away⟩ := FunctionalContract.member_others.mp present
      exact List.mem_filter.mpr ⟨entries p inside,links d used p inside away.symm⟩
    · intro r hr p hp diff
      change r ∈ (others s.1 d).map (trim s.2 (d,w d.2)) at hr
      change p ∈ (others s.1 d).map (trim s.2 (d,w d.2)) at hp
      obtain ⟨r,rPresent,rfl⟩ := List.mem_map.mp hr
      obtain ⟨p,pPresent,rfl⟩ := List.mem_map.mp hp
      exact links r (FunctionalContract.member_others.mp rPresent).1
        p (FunctionalContract.member_others.mp pPresent).1 diff
  · rintro ⟨x,hx,w,entries,links⟩
    let v := Function.update w d.2 x
    have inside {r : Domain} (hr : r ∈ s.1) (away : r.2 ≠ d.2) :
        trim s.2 (d,x) r ∈ (pin s (d,x)).1 :=
      List.mem_map_of_mem (FunctionalContract.member_others.mpr ⟨hr,away⟩)
    have chosen {r : Domain} (hr : r ∈ s.1) (away : r.2 ≠ d.2) :
        w r.2 ∈ r.1 ∧ allowed s.2 (offer d x) (offer r (w r.2)) = true :=
      List.mem_filter.mp (entries _ (inside hr away))
    refine ⟨v,?_,?_⟩
    · intro r hr
      by_cases eq : r.2 = d.2
      · obtain rfl := eq_of_id unique hr used eq
        simpa [v] using hx
      · simpa [v,Function.update_of_ne eq] using (chosen hr eq).1
    · intro r hr p hp diff
      by_cases rEq : r.2 = d.2
      · obtain rfl := eq_of_id unique hr used rEq
        simpa [v,Function.update_of_ne (Ne.symm diff)] using (chosen hp diff.symm).2
      · by_cases pEq : p.2 = d.2
        · obtain rfl := eq_of_id unique hp used pEq
          rw [allowed_symm]
          simpa [v,Function.update_of_ne diff] using (chosen hr diff).2
        · simpa [v,Function.update_of_ne rEq,Function.update_of_ne pEq,trim,offer,pin] using
            links _ (inside hr rEq) _ (inside hp pEq) diff

theorem split_exact {s : State} (unique : Unique s) {d : Domain} (used : d ∈ s.1)
    {b : Bool} (hit : split s d = some b) : b = true ↔ Model s := by
  unfold split summarize at hit
  split at hit
  · rename_i yes
    have bit : b = true := (Option.some.inj hit).symm
    obtain ⟨x,hx,witness⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    exact iff_of_true bit ((model_iff_pins unique used).mpr
      ⟨x,hx,(match_attempt_exact (pin_unique unique _) witness).mp rfl⟩)
  · split at hit
    · rename_i allNo
      have bit : b = false := (Option.some.inj hit).symm
      have impossible : ¬ Model s := by
        intro model
        obtain ⟨x,hx,pinned⟩ := (model_iff_pins unique used).mp model
        have claim := beq_iff_eq.mp (List.all_eq_true.mp allNo _ (List.mem_map_of_mem hx))
        exact Bool.false_ne_true ((match_attempt_exact (pin_unique unique _) claim).mpr pinned)
      rw [bit]
      exact iff_of_false Bool.false_ne_true impossible
    · contradiction

theorem split_complete {s : State} {d : Domain}
    (branches : ∀ x ∈ d.1, ∃ color, ChoiceMatching.Relations.Scheme
        (allowed (pin s (d,x)).2) (options (pin s (d,x)).1) color) :
    ∃ b, split s d = some b := by
  unfold split summarize
  split
  · exact ⟨true,rfl⟩
  · rename_i no
    have every : (branchAnswers s d).all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro output listed
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp listed
      obtain ⟨b,hb⟩ := match_attempt_complete (branches x hx)
      cases b with
      | false => simp [hb]
      | true => exact (no (List.contains_iff_mem.mpr (hb ▸ listed))).elim
    exact ⟨false,by simp [every]⟩

theorem pivot_attempt_exact {s : State} (unique : Unique s) {b : Bool}
    (hit : pivotAttempt s = some b) : b = true ↔ Model s := by
  obtain ⟨d,hd,done⟩ := List.exists_of_findSome?_eq_some hit
  exact split_exact unique hd done

theorem pivot_attempt_complete {s : State} {d : Domain} (used : d ∈ s.1)
    (branches : ∀ x ∈ d.1, ∃ color, ChoiceMatching.Relations.Scheme
        (allowed (pin s (d,x)).2) (options (pin s (d,x)).1) color) :
    ∃ b, pivotAttempt s = some b := by
  cases hit : pivotAttempt s with
  | some b => exact ⟨b,rfl⟩
  | none =>
    obtain ⟨b,splitHit⟩ := split_complete branches
    have none : split s d = none := List.findSome?_eq_none_iff.mp hit d used
    cases splitHit.symm.trans none

theorem pivot_complete_of_common_scheme {s : State} {d : Domain} (used : d ∈ s.1)
    {color : Choice → Choice}
    (common : ChoiceMatching.Relations.Scheme (allowed s.2) (options (others s.1 d)) color) :
    ∃ b, pivotAttempt s = some b :=
  pivot_attempt_complete used (fun x _ => ⟨color,pin_inherits_scheme common x⟩)

theorem attempt_exact {s : State} (unique : Unique s) {b : Bool}
    (hit : attempt s = some b) : b = true ↔ Model s := by
  cases prior : matchAttempt s with
  | none => exact pivot_attempt_exact unique (by simpa [attempt,prior] using hit)
  | some bit => exact match_attempt_exact unique (by simpa [attempt,prior] using hit)

theorem follow_exact {s : State} (unique : Unique s) {b : Bool}
    (hit : follow s = some b) : b = true ↔ ¬ Model s := by
  cases test : attempt s with
  | none => exact TripleExtension.follow_exact unique (by simpa [follow,test] using hit)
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

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingPivot
