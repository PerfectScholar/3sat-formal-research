import ResidualPhaseChoiceMatchingPairFeedback

/-! A greedy partition into classes of pairwise incompatible offers gives
a one-sided matching relaxation. Extra conflicts between classes may be
ignored by this relaxation. Only a failed matching is a verdict. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRelaxation

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport

abbrev Tags := List ChoiceMatching.Tag
abbrev Input := Relation × List Choice

def fits (rel : Relation) (ts : Tags) (a label : Choice) : Bool :=
  ts.all fun t => t.2 != label || (a.1 != t.1.1 && !allowed rel a t.1)

def label (p : Input) (ts : Tags) (a : Choice) : Choice :=
  ((ts.find? (fun t => p.2.contains t.2 && fits p.1 ts a t.2)).map Prod.snd).getD a

def insert (p : Input) (ts : Tags) (a : Choice) : Tags := (a,label p ts a) :: ts

def classify (p : Input) : Tags := p.2.foldl (insert p) []

def tags (s : State) : Tags := classify (s.2,(options s.1).dedup)

def refutes (s : State) : Bool := !ChoiceMatching.decideMatch (ChoiceMatching.lists (tags s) s.1)

def follow (s : State) : Option Bool :=
  if refutes s then some true else MatchingPairFeedback.follow s

def run (t rows : CNF Nat) : Option Bool :=
  if BinaryAffine.blocked t [] then some true else follow (start t rows)

structure Valid (rel : Relation) (ts : Tags) : Prop where
  representatives : ∀ t ∈ ts, t.2 ∈ ts.map Prod.fst
  incompatible : ∀ a ∈ ts, ∀ b ∈ ts, a.2 = b.2 → a.1.1 ≠ b.1.1 →
    allowed rel a.1 b.1 = false

/-- The newer instance retains a restricted row for every older row.
Options and compatible edges may disappear and additional rows may enter. -/
def Strengthens (new old : State) : Prop :=
  (∀ d ∈ old.1, ∃ e ∈ new.1, e.2 = d.2 ∧ e.1 ⊆ d.1) ∧ new.2 ⊆ old.2

def rowNarrows (old new : Domain) : Bool :=
  new.2 == old.2 && new.1.all old.1.contains

def checkStrengthening (new old : State) : Bool :=
  old.1.all (fun d => new.1.any (rowNarrows d)) && new.2.all old.2.contains

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem label_pool {p : Input} {ts : Tags} {a : Choice} (ha : a ∈ p.2) :
    label p ts a ∈ p.2 := by
  unfold label
  cases h : ts.find? (fun t => p.2.contains t.2 && fits p.1 ts a t.2) with
  | none => exact ha
  | some t =>
    have ok := List.find?_some (l := ts) (p := fun t => p.2.contains t.2 && fits p.1 ts a t.2) h
    exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp ok).1)

theorem insert_valid {p : Input} {ts : Tags} {a : Choice}
    (safe : Valid p.1 ts) (fresh : a ∉ ts.map Prod.fst) : Valid p.1 (insert p ts a) := by
  have labelValid : label p ts a = a ∨ label p ts a ∈ ts.map Prod.fst := by
    unfold label
    cases h : ts.find? (fun t => p.2.contains t.2 && fits p.1 ts a t.2) with
    | none => exact Or.inl rfl
    | some t => exact Or.inr (safe.representatives t (List.mem_of_find?_eq_some h))
  have clash {b : ChoiceMatching.Tag} (hb : b ∈ ts) (same : label p ts a = b.2) :
      allowed p.1 a b.1 = false := by
    unfold label at same
    cases h : ts.find? (fun t => p.2.contains t.2 && fits p.1 ts a t.2) with
    | none =>
      rw [h] at same
      change a = b.2 at same
      exact (fresh (same.symm ▸ safe.representatives b hb)).elim
    | some t =>
      have ok := List.find?_some (l := ts) (p := fun t => p.2.contains t.2 && fits p.1 ts a t.2) h
      have all := (Bool.and_eq_true_iff.mp ok).2
      have hit := List.all_eq_true.mp all b hb
      rw [h] at same
      change t.2 = b.2 at same
      have both : a.1 ≠ b.1.1 ∧ allowed p.1 a b.1 = false := by
        simpa [fits,same] using hit
      exact both.2
  constructor
  · intro t ht
    rcases List.mem_cons.mp ht with eq | old
    · subst t
      change label p ts a ∈ a :: ts.map Prod.fst
      exact List.mem_cons.mpr labelValid
    · exact List.mem_cons_of_mem _ (safe.representatives t old)
  · intro b hb c hc same apart
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact (apart rfl).elim
      · exact clash hc same
    · rcases List.mem_cons.mp hc with rfl | hc
      · rw [allowed_symm]
        exact clash hb same.symm
      · exact safe.incompatible b hb c hc same apart

private theorem fold_valid (p : Input) (todo : List Choice) {ts : Tags} (safe : Valid p.1 ts)
    (unique : todo.Nodup) (disjoint : ∀ a ∈ todo, a ∉ ts.map Prod.fst) :
    Valid p.1 (todo.foldl (insert p) ts) := by
  induction todo generalizing ts with
  | nil => exact safe
  | cons a todo ih =>
    obtain ⟨notRest,restUnique⟩ := List.nodup_cons.mp unique
    have fresh : a ∉ ts.map Prod.fst := disjoint a (List.mem_cons_self ..)
    apply ih (insert_valid safe fresh) restUnique
    intro x hx put
    change x ∈ a :: ts.map Prod.fst at put
    rcases List.mem_cons.mp put with rfl | old
    · exact notRest hx
    · exact disjoint x (List.mem_cons_of_mem _ hx) old

private theorem fold_domain (p : Input) (todo : List Choice) (ts : Tags) :
    (todo.foldl (insert p) ts).map Prod.fst = todo.reverse ++ ts.map Prod.fst := by
  induction todo generalizing ts with
  | nil => rfl
  | cons a todo ih =>
    simp only [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append,insert,List.map_cons]

theorem tags_valid (s : State) : Valid s.2 (tags s) := by
  unfold tags classify
  apply fold_valid (s.2,(options s.1).dedup)
  · exact ⟨by simp,by simp⟩
  · exact List.nodup_dedup _
  · simp

theorem tags_cover (s : State) {a : Choice} (ha : a ∈ options s.1) : a ∈ (tags s).map Prod.fst := by
  unfold tags classify
  simpa only [fold_domain,List.map_nil,List.append_nil,List.mem_reverse,List.mem_dedup] using ha

theorem tags_domain {s : State} {a : Choice} : a ∈ (tags s).map Prod.fst ↔ a ∈ options s.1 := by
  unfold tags classify
  simp only [fold_domain,List.map_nil,List.append_nil,List.mem_reverse,List.mem_dedup]

theorem refutes_empty_row {s : State} (unique : Unique s) {d : Domain}
    (live : d ∈ s.1) (empty : d.1 = []) : refutes s = true := by
  let ds := ChoiceMatching.lists (tags s) s.1
  have len : ds.length = s.1.length := by simp [ds,ChoiceMatching.lists]
  obtain ⟨i,hi,same⟩ := List.mem_iff_getElem.mp live
  let index : Fin ds.length := ⟨i,len.symm ▸ hi⟩
  have row : ds[index.val] = ChoiceMatching.rowColors (tags s) d := by
    simp only [ds,index,ChoiceMatching.lists,List.getElem_map,same]
  have none : ChoiceMatching.rowColors (tags s) d = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c appears
    obtain ⟨t,seen,_⟩ := List.mem_map.mp appears
    obtain ⟨present,id⟩ := List.mem_filter.mp seen
    have hit := tags_domain.mp (List.mem_map_of_mem present)
    obtain ⟨e,he,offerHit⟩ := List.mem_flatMap.mp hit
    obtain ⟨x,hx,exactOffer⟩ := List.mem_map.mp offerHit
    have eId : e.2 = d.2 := (congrArg Prod.fst exactOffer).trans (beq_iff_eq.mp id)
    have eEq := eq_of_id unique he live eId
    exact List.not_mem_nil (by simpa only [eEq,empty] using hx)
  change (!ChoiceMatching.decideMatch ds) = true
  cases h : ChoiceMatching.decideMatch ds
  · rfl
  · obtain ⟨f,_,fits⟩ := (ChoiceMatching.decideMatch_exact _).mp h
    exact (List.not_mem_nil (by simpa only [row,none] using fits index)).elim

theorem model_gives_matching {s : State} {ts : Tags} (unique : Unique s)
    (safe : Valid s.2 ts) (cover : options s.1 ⊆ ts.map Prod.fst)
    (yes : Model s) : ChoiceMatching.Matchable (ChoiceMatching.lists ts s.1) := by
  obtain ⟨w,entries,links⟩ := yes
  let ds := ChoiceMatching.lists ts s.1
  let row (i : Fin ds.length) : Domain := s.1[i.val]'(by simpa [ds,ChoiceMatching.lists] using i.isLt)
  have listed (i : Fin ds.length) : row i ∈ s.1 := List.getElem_mem ..
  have domain (i : Fin ds.length) : ∃ t ∈ ts, t.1 = offer (row i) (w (row i).2) := by
    have h := cover (offer_mem (listed i) (entries (row i) (listed i)))
    obtain ⟨t,ht,same⟩ := List.mem_map.mp h
    exact ⟨t,ht,same⟩
  choose picked used identity using domain
  refine ⟨fun i => (picked i).2,?_,?_⟩
  · intro i j same
    by_contra different
    have distinct : (row i).2 ≠ (row j).2 := by
      intro eq
      apply different
      apply Fin.ext
      apply (List.Nodup.getElem_inj_iff unique
        (hi := by simpa [ds,ChoiceMatching.lists] using i.isLt)
        (hj := by simpa [ds,ChoiceMatching.lists] using j.isLt)).mp
      simpa only [List.getElem_map,row] using eq
    have away : (picked i).1.1 ≠ (picked j).1.1 := by simpa only [identity,offer] using distinct
    have no := safe.incompatible _ (used i) _ (used j) same away
    rw [identity,identity] at no
    exact Bool.false_ne_true (no.symm.trans (links (row i) (listed i) (row j) (listed j) distinct))
  · intro i
    change (picked i).2 ∈ ds[i.val]
    simp only [ds,ChoiceMatching.lists,List.getElem_map]
    change (picked i).2 ∈ ChoiceMatching.rowColors ts (row i)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨used i,by simp [identity,offer]⟩)

theorem refutes_sound {s : State} (unique : Unique s) (rejected : refutes s = true) : ¬ Model s := by
  intro yes
  have matched := model_gives_matching unique (tags_valid s) (fun _ h => tags_cover s h) yes
  have bit := (ChoiceMatching.decideMatch_exact _).mpr matched
  simp [refutes,bit] at rejected

theorem strengthening_check_exact (new old : State) : checkStrengthening new old = true ↔ Strengthens new old := by
  simp only [checkStrengthening,rowNarrows,Strengthens,Bool.and_eq_true,List.all_eq_true,
    List.any_eq_true,List.contains_iff_mem,beq_iff_eq]
  rfl

theorem stronger_model {new old : State} (tight : Strengthens new old) (yes : Model new) : Model old := by
  obtain ⟨w,entries,links⟩ := yes
  refine ⟨w,?_,?_⟩
  · intro d hd
    obtain ⟨e,he,same,small⟩ := tight.1 d hd
    exact small (same ▸ entries e he)
  · intro d hd e he apart
    obtain ⟨a,ha,ida,_⟩ := tight.1 d hd
    obtain ⟨b,hb,idb,_⟩ := tight.1 e he
    have distinct : a.2 ≠ b.2 := by simpa only [ida,idb] using apart
    have same : allowed new.2 (offer d (w d.2)) (offer e (w e.2)) = true := by
      simpa only [offer,ida,idb] using links a ha b hb distinct
    have both := Bool.and_eq_true_iff.mp same
    exact Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr (tight.2 (List.contains_iff_mem.mp both.1)),
       List.contains_iff_mem.mpr (tight.2 (List.contains_iff_mem.mp both.2))⟩

theorem refutation_survives {new old : State} (unique : Unique old) (tight : Strengthens new old)
    (rejected : refutes old = true) : ¬ Model new :=
  refutes_sound unique rejected ∘ stronger_model tight

theorem reuse_refutation {new old : State} (unique : Unique old) (checked : checkStrengthening new old = true)
    (stored : refutes old = true) : ¬ Model new :=
  refutation_survives unique ((strengthening_check_exact new old).mp checked) stored

theorem follow_exact {s : State} (unique : Unique s) {b : Bool} (hit : follow s = some b) :
    b = true ↔ ¬ Model s := by
  by_cases rejected : refutes s = true
  · have bit : b = true := by simpa [follow,rejected] using hit.symm
    exact iff_of_true bit (refutes_sound unique rejected)
  · exact MatchingPairFeedback.follow_exact unique (by simpa [follow,rejected] using hit)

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

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingRelaxation
