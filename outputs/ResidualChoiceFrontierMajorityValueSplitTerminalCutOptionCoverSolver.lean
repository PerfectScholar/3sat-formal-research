import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCover
import Mathlib.Data.List.GetD

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options

open Merge (Edges connected connected_exact)

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((words n).map (false::·)) ++ ((words n).map (true::·))

theorem words_exact {n : Nat} {w : List Bool} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b rest => cases b <;> simp [words,ih]

theorem words_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]; omega

def wordTable (cap : Nat) : List (List (List Bool)) := (List.range (cap+1)).map words
def masks (cap : Nat) (cover : Edges) : List (List Bool) := (wordTable cap).getD cover.length []

theorem masks_are_words {cap : Nat} {cover : Edges} (small : cover.length ≤ cap) :
    masks cap cover = words cover.length := by
  have inTable : cover.length < (wordTable cap).length := by
    simpa [wordTable] using Nat.lt_succ_of_le small
  rw [masks,List.getD_eq_getElem _ _ inTable]
  simp [wordTable]

theorem mask_count {cap : Nat} {cover : Edges} (small : cover.length ≤ cap) :
    (masks cap cover).length = 2^cover.length := by rw [masks_are_words small,words_count]

def active (cover : Edges) (word : List Bool) : Edges :=
  ((cover.zip word).filter Prod.snd).map Prod.fst

private theorem active_known (a : Nat → Bool) (cover : Edges) (e : Link) :
    e ∈ active cover (cover.map fun v => a v.1 == a v.2) ↔ e ∈ cover ∧ Agree a e := by
  induction cover with
  | nil => simp [active]
  | cons c rest ih =>
    have row : (a c.1 == a c.2) = true ↔ Agree a c := beq_iff_eq
    cases h : a c.1 == a c.2 with
    | false =>
      have bad : ¬ Agree a c := fun x => Bool.noConfusion (h.symm.trans (row.mpr x))
      simp [active,h,List.zip_cons_cons] at ih ⊢
      rw [ih]
      by_cases eq : e = c
      · subst e; simp [bad]
      · simp [eq]
    | true =>
      have good := row.mp h
      simp [active,h,List.zip_cons_cons] at ih ⊢
      rw [ih]
      by_cases eq : e = c
      · subst e; simp [good]
      · simp [eq]

def pick (cover chosen : Edges) (c : Clause) : Link :=
  if chosen.contains c.1 then c.1
  else if chosen.contains c.2 then c.2
  else if cover.contains c.1 then c.2 else c.1

theorem pick_valid (cover chosen : Edges) (c : Clause) :
    pick cover chosen c = c.1 ∨ pick cover chosen c = c.2 := by
  by_cases first : c.1 ∈ chosen
  · simp [pick,first]
  · by_cases second : c.2 ∈ chosen
    · simp [pick,first,second]
    · by_cases inCover : c.1 ∈ cover <;> simp [pick,first,second,inCover]

private theorem pick_follows_model {a : Nat → Bool} {cs : Clauses} {cover : Edges}
    (covered : Covers cs cover) (works : Holds a cs) {c : Clause} (hc : c ∈ cs) :
    Agree a (pick cover (active cover (cover.map fun e => a e.1 == a e.2)) c) := by
  let chosen := active cover (cover.map fun e => a e.1 == a e.2)
  have membership (e : Link) : e ∈ chosen ↔ e ∈ cover ∧ Agree a e := active_known .. 
  change Agree a (pick cover chosen c)
  by_cases left : c.1 ∈ chosen
  · simpa [pick,left] using (membership _).mp left |>.2
  · by_cases right : c.2 ∈ chosen
    · simpa [pick,left,right] using (membership _).mp right |>.2
    · by_cases inCover : c.1 ∈ cover
      · have no : ¬ Agree a c.1 := fun h => left ((membership _).mpr ⟨inCover,h⟩)
        simpa [pick,left,right,inCover] using (works c hc).resolve_left no
      · have other := (covered c hc).resolve_left inCover
        have no : ¬ Agree a c.2 := fun h => right ((membership _).mpr ⟨other,h⟩)
        simpa [pick,left,right,inCover] using (works c hc).resolve_right no

abbrev Data := Ports.Ends × (Edges × Clauses)

def snapshot (q : Query) : Data := (q.2,prepare q)

def emitted (d : Data) (cover : Edges) (word : List Bool) : Edges :=
  let chosen := active cover word
  d.2.1 ++ (chosen ++ d.2.2.map (pick cover chosen))

theorem emitted_size (d : Data) (cover : Edges) (word : List Bool) :
    (emitted d cover word).length ≤ d.2.1.length+cover.length+d.2.2.length := by
  have chosen : (active cover word).length ≤ cover.length := by
    rw [active,List.length_map]
    exact (List.length_filter_le ..).trans (by rw [List.length_zip]; exact min_le_left ..)
  simp only [emitted,List.length_append,List.length_map]
  omega

theorem emitted_snapshot_size (q : Query) (cover : Edges) (word : List Bool) :
    (emitted (snapshot q) cover word).length ≤ 2*q.1.length+cover.length := by
  have specs : (obligations q).length ≤ q.1.length := by
    rw [obligations,List.length_map]
    exact List.length_filter_le ..
  have compiledSize : (mandatory (obligations q)).length ≤ (obligations q).length := by
    unfold mandatory
    refine (List.dedup_sublist _).length_le.trans ?_
    rw [List.length_map]
    exact List.length_filter_le ..
  have still : (residual (obligations q) (mandatory (obligations q))).length ≤ (obligations q).length :=
    List.length_filter_le ..
  have bound := emitted_size (snapshot q) cover word
  change (emitted (snapshot q) cover word).length ≤ (mandatory (obligations q)).length+
    cover.length+(residual (obligations q) (mandatory (obligations q))).length at bound
  omega

def test (d : Data) (cover : Edges) (word : List Bool) : Bool :=
  !(connected (emitted d cover word) d.1.1 d.1.2)

theorem test_sound {q : Query} {cover : Edges} {word : List Bool}
    (passed : test (snapshot q) cover word = true) : Pinned q := by
  let g := emitted (snapshot q) cover word
  let a := connected g q.2.1
  have hi : a q.2.1 = true := (connected_exact ..).mpr .refl
  have lo : a q.2.2 = false := by simpa [test,snapshot,a,g] using passed
  have known := Ports.Wide.component_assignment g q.2.1
  have retains : Anchors.Respect (prepare q).1 a := by
    intro e used
    exact known e (List.mem_append_left _ used)
  have all : Holds a (prepare q).2 := by
    intro c used
    have selected := known _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map_of_mem (f := pick cover (active cover word)) used)))
    exact (pick_valid cover (active cover word) c).elim
      (fun same => .inl (same ▸ selected)) (fun same => .inr (same ▸ selected))
  exact ⟨a,(preparation_exact hi lo).mpr ⟨retains,all⟩,hi,lo⟩

theorem covered_test_complete {q : Query} {cap : Nat} {cover : Edges}
    (covered : Covers (prepare q).2 cover) (small : cover.length ≤ cap) (has : Pinned q) :
    ∃ word ∈ masks cap cover, test (snapshot q) cover word = true := by
  obtain ⟨a,works,hi,lo⟩ := has
  obtain ⟨fixed,body⟩ := (preparation_exact hi lo).mp works
  let word := cover.map fun e => a e.1 == a e.2
  have live : word ∈ masks cap cover := by
    rw [masks_are_words small,words_exact]
    exact List.length_map _
  refine ⟨word,live,?_⟩
  have all : Anchors.Respect (emitted (snapshot q) cover word) a := by
    intro e inGraph
    rcases List.mem_append.mp inGraph with mandatory | tail
    · exact fixed e mandatory
    · rcases List.mem_append.mp tail with marked | concluded
      · exact ((active_known a cover e).mp marked).2
      · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp concluded
        exact pick_follows_model covered body hr
  have separated : connected (emitted (snapshot q) cover word) q.2.1 q.2.2 = false :=
    Bool.eq_false_iff.mpr (fun joined => by
      have equality := Anchors.path_equal all ((connected_exact ..).mp joined)
      exact Bool.noConfusion (hi.symm.trans (equality.trans lo)))
  change (!(connected (emitted (snapshot q) cover word) q.2.1 q.2.2)) = true
  simp [separated]

def useCover (cap : Nat) (d : Data) (cover : Edges) : Bool :=
  (masks cap cover).any (test d cover)

theorem useCover_exact {q : Query} {cap : Nat} {cover : Edges}
    (covered : Covers (prepare q).2 cover) (small : cover.length ≤ cap) :
    useCover cap (snapshot q) cover = true ↔ Pinned q := by
  constructor
  · intro h
    obtain ⟨_,_,ok⟩ := List.any_eq_true.mp h
    exact test_sound ok
  · exact fun has => List.any_eq_true.mpr (covered_test_complete covered small has)

def attempt (cap : Nat) (d : Data) : Option Bool :=
  if connected d.2.1 d.1.1 d.1.2 then some false
  else (findCover cap d.2.2).map (useCover cap d)

def solve (cap : Nat) (q : Query) : Option Bool := attempt cap (snapshot q)

theorem solve_sound {cap : Nat} {q : Query} {answer : Bool} (hit : solve cap q = some answer) :
    answer = true ↔ Pinned q := by
  by_cases forced : connected (prepare q).1 q.2.1 q.2.2 = true
  · have no : ¬ Pinned q := by
      rintro ⟨a,works,hi,lo⟩
      have links := ((preparation_exact hi lo).mp works).1
      have pins := Anchors.path_equal links ((connected_exact ..).mp forced)
      exact Bool.noConfusion (hi.symm.trans (pins.trans lo))
    have off : answer = false := by simpa [solve,attempt,snapshot,forced] using hit.symm
    simp [off,no]
  · cases choice : findCover cap (prepare q).2 with
    | none => simp [solve,attempt,snapshot,forced,choice] at hit
    | some cover =>
      have output : answer = useCover cap (snapshot q) cover := by
        simpa [solve,attempt,snapshot,forced,choice] using hit.symm
      obtain ⟨known,small⟩ := findCover_sound choice
      rw [output]
      exact useCover_exact known small

theorem solve_complete_at_cover {cap : Nat} {q : Query}
    (hasCover : ∃ cover,Covers (prepare q).2 cover ∧ cover.length ≤ cap) :
    ∃ answer,solve cap q = some answer := by
  by_cases forced : connected (prepare q).1 q.2.1 q.2.2 = true
  · exact ⟨false,by simp [solve,attempt,snapshot,forced]⟩
  · obtain ⟨cover,done⟩ := (findCover_exact cap (prepare q).2).mpr hasCover
    exact ⟨useCover cap (snapshot q) cover,by simp [solve,attempt,snapshot,forced,done]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
