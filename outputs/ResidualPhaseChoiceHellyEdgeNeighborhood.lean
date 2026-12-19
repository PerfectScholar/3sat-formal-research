import ResidualPhaseChoiceHellyNeighborhood

/-! A common support over the common neighborhood of an edge extends
every coherent selection containing the edge. Peel only such edges. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.EdgeNeighborhood

open ChoicePair (Choice Edge Relation Domain State Model Unique allowed)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)
open Neighborhood (hasWitness clique)

abbrev Stage := Relation × Bool

def withRel (d : Data) (rel : Relation) : Data := (d.1,(rel,d.2.2))

def eligibleEdge (d : Data) (e : Edge) : Bool :=
  d.2.2.contains e.1 && d.2.2.contains e.2 && decide (e.1.1 < e.2.1) && allowed d.2.1 e.1 e.2

def queries (d : Data) : List Edge := (d.2.1.filter (eligibleEdge d)).dedup

def commonNeighbors (d : Data) (e : Edge) : List Choice :=
  d.2.2.filter fun a => coherent d.2.1 e.1 a && coherent d.2.1 e.2 a

def review (d : Data) (e : Edge) : Option Bool :=
  let ns := commonNeighbors d e
  if hasWitness d ns then some true else if clique d.2.1 ns then some false else none

def select (d : Data) : Option (Edge × Option Bool) :=
  ((queries d).map fun e => (e,review d e)).find? (fun p => p.2.isSome)

def cut (rel : Relation) (e : Edge) : Relation :=
  rel.filter fun x => x != e && x != (e.2,e.1)

def applyReview (rel : Relation) (item : Edge × Option Bool) : Stage :=
  match item.2 with
  | some true => (cut rel item.1,false)
  | some false => (rel,true)
  | none => (rel,false)

def step (d : Data) (s : Stage) : Stage :=
  if s.2 then s else (select (withRel d s.1)).elim s (applyReview s.1)

def sweepEdges (d : Data) : Stage := (step d)^[d.2.1.length + 1] (d.2.1,false)

def unary (d : Data) : Bool :=
  !d.1.2.1.isEmpty && d.2.2.all (fun a => d.1.2.1.any (fun w => supports d.1 w a))

def inspect (d : Data) : Option Bool :=
  if unary d then
    let s := sweepEdges d
    if s.2 then some false else if (queries (withRel d s.1)).isEmpty then some true else none
  else some false

def inspectWide (d : Data) : Option Bool := (Neighborhood.inspect d).orElse fun _ => inspect d

def resolves (d : Data) (t : Triple) (z : Witnesses) : Bool :=
  let compact := MaximalSupports.compress (narrow d t z)
  if compact.1.2.1.length ≤ 3 then short compact else inspectWide compact == some true

def refined := refinedWith resolves
def eligible (s : State) (r : Domain) : Bool := Local.eligible s r || refined s r
def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def finish (s : State) : Option Bool := ChoicePair.decideResidual (sweep s)

set_option maxHeartbeats 4800000
set_option maxRecDepth 14500

theorem query_spec {d : Data} {e : Edge} (seen : e ∈ queries d) :
    e ∈ d.2.1 ∧ e.1 ∈ d.2.2 ∧ e.2 ∈ d.2.2 ∧ e.1.1 < e.2.1 ∧ coherent d.2.1 e.1 e.2 = true := by
  obtain ⟨here,good⟩ := List.mem_filter.mp (List.mem_dedup.mp seen)
  obtain ⟨internal,link⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨both,ids⟩ := Bool.and_eq_true_iff.mp internal
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
  have lt : e.1.1 < e.2.1 := of_decide_eq_true ids
  exact ⟨here,List.contains_iff_mem.mp left,List.contains_iff_mem.mp right,lt,by simpa [coherent,Nat.ne_of_lt lt] using link⟩

theorem query_of_pair {d : Data} {a b : Choice} (left : a ∈ d.2.2) (right : b ∈ d.2.2)
    (apart : a ≠ b) (link : coherent d.2.1 a b = true) : (a,b) ∈ queries d ∨ (b,a) ∈ queries d := by
  have ok := Anchored.link_of_coherent apart link
  obtain ⟨ids,yes⟩ := Bool.and_eq_true_iff.mp ok
  have ne : a.1 ≠ b.1 := bne_iff_ne.mp ids
  have listed {x y : Choice} (hx : x ∈ d.2.2) (hy : y ∈ d.2.2) (lt : x.1 < y.1)
      (linked : allowed d.2.1 x y = true) : (x,y) ∈ queries d := by
    have raw := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp linked).1
    apply List.mem_dedup.mpr
    apply List.mem_filter.mpr
    exact ⟨raw,by simp [eligibleEdge,hx,hy,lt,linked]⟩
  rcases lt_or_gt_of_ne ne with ab | ba
  · exact Or.inl (listed left right ab yes)
  · exact Or.inr (listed right left ba ((ChoicePair.allowed_symm d.2.1 b a).trans yes))

theorem coherent_sublist {small old : Relation} (sub : small.Sublist old) {a b : Choice}
    (h : coherent small a b = true) : coherent old a b = true := by
  by_cases same : a.1 = b.1
  · simpa [coherent,same] using h
  · have allowedIn : allowed small a b = true := by simpa [coherent,same] using h
    simpa [coherent,same] using ChoicePair.allowed_sublist sub allowedIn

private theorem coherent_off_cut {rel : Relation} {e : Edge} {a b : Choice}
    (before : coherent rel a b = true) (forward : (a,b) ≠ e) (backward : (b,a) ≠ e) :
    coherent (cut rel e) a b = true := by
  by_cases same : a.1 = b.1
  · simpa [coherent,same] using before
  · have old : allowed rel a b = true := by simpa [coherent,same] using before
    have rights := Bool.and_eq_true_iff.mp old
    have noForward : (a,b) ≠ (e.2,e.1) := fun h => backward (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have noBackward : (b,a) ≠ (e.2,e.1) := fun h => forward (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have first : (a,b) ∈ cut rel e := List.mem_filter.mpr
      ⟨List.contains_iff_mem.mp rights.1,by simp [forward,noForward]⟩
    have second : (b,a) ∈ cut rel e := List.mem_filter.mpr
      ⟨List.contains_iff_mem.mp rights.2,by simp [backward,noBackward]⟩
    simp [coherent,same,allowed,first,second]

theorem cut_exact {d : Data} {e : Edge} (ready : review d e = some true) :
    AllCoherent (withRel d (cut d.2.1 e)) ↔ AllCoherent d := by
  have yes : hasWitness d (commonNeighbors d e) = true := by
    unfold review at ready
    by_contra no
    simp only [ite_eq_right no] at ready
    split at ready <;> contradiction
  constructor
  · intro after q present paired
    by_cases both : e.1 ∈ q ∧ e.2 ∈ q
    · obtain ⟨w,hw,good⟩ := (Neighborhood.has_witness_exact ..).mp yes
      refine ⟨w,hw,fun a ha => good a (List.mem_filter.mpr ⟨present a ha,?_⟩)⟩
      exact Bool.and_eq_true_iff.mpr ⟨paired _ both.1 a ha,paired _ both.2 a ha⟩
    · apply after q present
      intro a ha b hb
      have keep {x y : Choice} (hx : x ∈ q) (hy : y ∈ q) : (x,y) ≠ e :=
        fun eq => both ⟨(congrArg Prod.fst eq) ▸ hx,(congrArg Prod.snd eq) ▸ hy⟩
      exact coherent_off_cut (paired a ha b hb) (keep ha hb) (keep hb ha)
  · intro before q present paired
    exact before q present (fun a ha b hb => coherent_sublist List.filter_sublist (paired a ha b hb))

theorem review_rejects {d : Data} {e : Edge} (hit : review d e = some false) : ¬ AllCoherent d := by
  have no : hasWitness d (commonNeighbors d e) ≠ true := by
    intro yes
    simp [review,yes] at hit
  have pair : clique d.2.1 (commonNeighbors d e) = true := by
    unfold review at hit
    rw [ite_eq_right no] at hit
    split at hit
    · assumption
    · contradiction
  intro passes
  exact no ((Neighborhood.has_witness_exact ..).mpr
    (passes (commonNeighbors d e) (fun b hb => (List.mem_filter.mp hb).1) ((Neighborhood.clique_exact ..).mp pair)))

private theorem select_spec {d : Data} {e : Edge} {r : Option Bool} (hit : select d = some (e,r)) :
    e ∈ queries d ∧ review d e = r ∧ r.isSome = true := by
  have seen := List.mem_of_find?_eq_some hit
  obtain ⟨b,hb,equal⟩ := List.mem_map.mp seen
  have same : b = e := congrArg Prod.fst equal
  subst b
  have usable : r.isSome = true := List.find?_some (p := fun p : Edge × Option Bool => p.2.isSome) hit
  exact ⟨hb,congrArg Prod.snd equal,usable⟩

theorem step_sublist (d : Data) (s : Stage) : (step d s).1.Sublist s.1 := by
  by_cases stopped : s.2 = true
  · simp [step,stopped,List.Sublist.refl]
  cases read : select (withRel d s.1) with
  | none => simp [step,stopped,read,List.Sublist.refl]
  | some item =>
    obtain ⟨e,r⟩ := item
    rcases r with _ | (_ | _) <;> simp [step,stopped,read,applyReview,List.Sublist.refl,cut,List.filter_sublist]

theorem step_exact (d : Data) (s : Stage) :
    (AllCoherent (withRel d (step d s).1) ↔ AllCoherent (withRel d s.1)) ∧
      ((step d s).2 = true → s.2 = true ∨ ¬ AllCoherent (withRel d s.1)) := by
  by_cases stopped : s.2 = true
  · simp [step,stopped]
  cases read : select (withRel d s.1) with
  | none => simp [step,stopped,read]
  | some item =>
    obtain ⟨e,r⟩ := item
    have seen := select_spec read
    rcases r with _ | (_ | _)
    · simp at seen
    · rw [step,ite_eq_right stopped,read]
      exact ⟨Iff.rfl,fun _ => Or.inr (review_rejects seen.2.1)⟩
    · have keep := cut_exact seen.2.1
      rw [step,ite_eq_right stopped,read]
      exact ⟨keep,fun h => by contradiction⟩

theorem sweep_properties (d : Data) :
    (sweepEdges d).1.Sublist d.2.1 ∧
      (AllCoherent (withRel d (sweepEdges d).1) ↔ AllCoherent d) ∧
      ((sweepEdges d).2 = true → ¬ AllCoherent d) := by
  have run (n : Nat) :
      let s := (step d)^[n] (d.2.1,false)
      s.1.Sublist d.2.1 ∧ (AllCoherent (withRel d s.1) ↔ AllCoherent d) ∧ (s.2 = true → ¬ AllCoherent d) := by
    induction n with
    | zero => exact ⟨List.Sublist.refl _,Iff.rfl,fun h => by contradiction⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let prev := (step d)^[n] (d.2.1,false)
      have next := step_exact d prev
      refine ⟨(step_sublist d prev).trans ih.1,next.1.trans ih.2.1,fun stopped => ?_⟩
      rcases next.2 stopped with old | failed
      · exact ih.2.2 old
      · exact failed ∘ ih.2.1.mpr
  exact run _

theorem unary_of_all_coherent {d : Data} (pass : AllCoherent d) : unary d = true := by
  obtain ⟨w,hw,_⟩ := pass [] (by simp) (by simp)
  have menu : d.1.2.1.isEmpty = false := by
    cases h : d.1.2.1 with
    | nil => simp [h] at hw
    | cons => rfl
  refine Bool.and_eq_true_iff.mpr ⟨by simp [menu],List.all_eq_true.mpr ?_⟩
  intro a ha
  have self : coherent d.2.1 a a = true := by simp [coherent]
  obtain ⟨p,hp,support⟩ := pass [a] (by simpa) (by simpa using self)
  exact List.any_eq_true.mpr ⟨p,hp,support a (by simp)⟩

theorem all_coherent_of_unary {d : Data} (pass : unary d = true) (noEdges : queries d = []) : AllCoherent d := by
  obtain ⟨nonempty,domains⟩ := Bool.and_eq_true_iff.mp pass
  have menu : d.1.2.1 ≠ [] := fun h => by simp [h] at nonempty
  intro q live linked
  rcases q with _ | ⟨a,tail⟩
  · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ menu
    exact ⟨w,hw,by simp⟩
  · have aLive : a ∈ a :: tail := by simp
    obtain ⟨w,hw,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp domains a (live a aLive))
    refine ⟨w,hw,fun b hb => ?_⟩
    by_cases e : a = b
    · exact e ▸ ok
    · have query := query_of_pair (live a aLive) (live b hb) e (linked a aLive b hb)
      simp [noEdges] at query

theorem inspect_exact {d : Data} {b : Bool} (hit : inspect d = some b) : b = true ↔ AllCoherent d := by
  by_cases h : unary d = true
  · rw [inspect,ite_eq_left h] at hit
    change (if (sweepEdges d).2 then some false else if (queries (withRel d (sweepEdges d).1)).isEmpty then some true else none) = some b at hit
    have evidence := sweep_properties d
    split at hit
    · rename_i stopped
      have equal : false = b := Option.some.inj hit
      simp [← equal,evidence.2.2 stopped]
    · split at hit
      · rename_i empty
        have equal : true = b := Option.some.inj hit
        have proven := all_coherent_of_unary (d := withRel d (sweepEdges d).1) h (List.isEmpty_iff.mp empty)
        simpa [← equal] using evidence.2.1.mp proven
      · contradiction
  · rw [inspect,ite_eq_right h] at hit
    have equal : false = b := Option.some.inj hit
    have no : ¬ AllCoherent d := h ∘ unary_of_all_coherent
    simp [← equal,no]

def rank (s : Stage) : Nat := if s.2 then 0 else s.1.length + 1

theorem step_decreases {d : Data} {s : Stage} (changed : step d s ≠ s) : rank (step d s) < rank s := by
  have notStopped : s.2 ≠ true := fun h => changed (by simp [step,h])
  cases read : select (withRel d s.1) with
  | none => exact False.elim (changed (by simp [step,notStopped,read]))
  | some item =>
    obtain ⟨e,r⟩ := item
    have seen := select_spec read
    rcases r with _ | (_ | _)
    · simp at seen
    · simp [step,notStopped,read,applyReview,rank]
    · have less : (cut s.1 e).length < s.1.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨e,(query_spec seen.1).1,by simp⟩
      simpa [step,notStopped,read,applyReview,rank] using less

theorem sweep_fixed (d : Data) : step d (sweepEdges d) = sweepEdges d := by
  have stop (fuel : Nat) (s : Stage) (enough : rank s ≤ fuel) : step d ((step d)^[fuel] s) = (step d)^[fuel] s := by
    induction fuel generalizing s with
    | zero =>
      change step d s = s
      by_contra changed
      have smaller := step_decreases changed
      omega
    | succ fuel ih =>
      by_cases stable : step d s = s
      · rw [Function.iterate_fixed stable,stable]
      · rw [Function.iterate_succ_apply]
        have less := step_decreases stable
        exact ih _ (by omega)
  exact stop _ _ le_rfl

def NoTriangle (d : Data) : Prop :=
  ∀ a ∈ d.2.2, ∀ b ∈ d.2.2, a ≠ b → coherent d.2.1 a b = true →
    ∀ c ∈ d.2.2, coherent d.2.1 a c = true → coherent d.2.1 b c = true → c = a ∨ c = b

theorem no_triangle_monotone {d : Data} {rel : Relation} (triangleFree : NoTriangle d) (sub : rel.Sublist d.2.1) :
    NoTriangle (withRel d rel) :=
  fun a ha b hb diff ab c hc ac bc => triangleFree a ha b hb diff (coherent_sublist sub ab) c hc
    (coherent_sublist sub ac) (coherent_sublist sub bc)

theorem clique_of_no_triangle {d : Data} {e : Edge} (triangleFree : NoTriangle d) (found : e ∈ queries d) :
    clique d.2.1 (commonNeighbors d e) = true := by
  obtain ⟨_,a,b,lt,link⟩ := query_spec found
  have apart : e.1 ≠ e.2 := fun eq => (Nat.ne_of_lt lt) (congrArg Prod.fst eq)
  have member (x : Choice) (hx : x ∈ commonNeighbors d e) : x = e.1 ∨ x = e.2 := by
    obtain ⟨inPool,checks⟩ := List.mem_filter.mp hx
    have edges := Bool.and_eq_true_iff.mp checks
    exact triangleFree _ a _ b apart link x inPool edges.1 edges.2
  have back := (Critical.coherent_symm d.2.1 e.2 e.1).trans link
  have refl (a : Choice) : coherent d.2.1 a a = true := by simp [coherent]
  apply (Neighborhood.clique_exact ..).mpr
  intro x hx y hy
  rcases member x hx with eq | eq <;> rcases member y hy with eq' | eq' <;> rw [eq,eq'] <;> first | assumption | apply refl

theorem inspect_total_of_no_triangle {d : Data} (triangleFree : NoTriangle d) : inspect d ≠ none := by
  intro unknown
  have u : unary d = true := Bool.eq_true_of_not_eq_false (fun bad => by simp [inspect,bad] at unknown)
  let s := sweepEdges d
  let remainder := withRel d s.1
  have notStopped : s.2 ≠ true := fun stopped => by simp [inspect,u,show (sweepEdges d).2 = true from stopped] at unknown
  have someEdge : queries remainder ≠ [] := fun nil => by
    simp [inspect,u,show (sweepEdges d).2 ≠ true from notStopped,
      show queries (withRel d (sweepEdges d).1) = [] from nil] at unknown
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ someEdge
  have closed := clique_of_no_triangle (no_triangle_monotone triangleFree (sweep_properties d).1) he
  have qualifies : (review remainder e).isSome = true := by
    change (if hasWitness remainder (commonNeighbors remainder e) then some true else
      if clique remainder.2.1 (commonNeighbors remainder e) then some false else (none : Option Bool)).isSome = true
    rw [ite_eq_left closed]
    split <;> rfl
  cases selected : select remainder with
  | none =>
    have noneFound := List.find?_eq_none.mp selected (e,review remainder e) (List.mem_map_of_mem he)
    exact noneFound qualifies
  | some item =>
    obtain ⟨x,r⟩ := item
    have spec := select_spec selected
    have fixed : step d s = s := sweep_fixed d
    have selected' : select (withRel d s.1) = some (x,r) := selected
    rcases r with _ | (_ | _)
    · simp at spec
    · have stop : (s.1,true) = s := by simpa [step,notStopped,selected',applyReview] using fixed
      exact notStopped (congrArg Prod.snd stop).symm
    · have eq : (cut s.1 x).length = s.1.length := by
        simpa [step,notStopped,selected',applyReview] using congrArg (fun t : Stage => t.1.length) fixed
      have lt : (cut s.1 x).length < s.1.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨x,(query_spec spec.1).1,by simp⟩
      exact (Nat.ne_of_lt lt) eq

theorem inspect_wide_exact {d : Data} {b : Bool} (hit : inspectWide d = some b) : b = true ↔ AllCoherent d := by
  cases h : Neighborhood.inspect d with
  | none => exact inspect_exact (by simpa only [inspectWide,h,Option.orElse_none] using hit)
  | some bit =>
    have eq : bit = b := by simpa only [inspectWide,h,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ Neighborhood.inspect_exact h

theorem resolves_sound {d : Data} {t : Triple} {z : Witnesses} (pass : resolves d t z = true) : TailLift d t z := by
  let compact := MaximalSupports.compress (narrow d t z)
  change (if compact.1.2.1.length ≤ 3 then short compact else inspectWide compact == some true) = true at pass
  apply narrow_exact.mp
  apply (MaximalSupports.compress_all_coherent (narrow d t z)).mp
  change AllCoherent compact
  by_cases width : compact.1.2.1.length ≤ 3
  · exact all_coherent_of_short width (by simpa only [ite_eq_left width] using pass)
  · have result : inspectWide compact = some true := beq_iff_eq.mp (by simpa only [ite_eq_right width] using pass)
    exact (inspect_wide_exact result).mp rfl

theorem refined_project_exact {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (pass : refined s r = true) : Model (project s r) ↔ Model s :=
  refined_with_project_exact resolves_sound unique used nonempty pass

theorem advance_exact {s : State} (unique : Unique s) : Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa [advance,empty] using unique
  cases selected : pick s with
  | none => simpa [advance,empty,selected] using unique
  | some r =>
    have seen := List.mem_of_find?_eq_some selected
    have nonempty : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr ⟨r,seen,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,selected]
    refine ⟨project_unique unique,?_⟩
    rcases Bool.or_eq_true_iff.mp (List.find?_some selected : eligible s r = true) with old | added
    · exact project_exact unique seen nonempty ((Local.eligible_eq s r) ▸ old)
    · exact refined_project_exact unique seen nonempty added

theorem sweep_exact {s : State} (unique : Unique s) : Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact invariant _

theorem finish_exact {s : State} (unique : Unique s) {b : Bool} (out : finish s = some b) :
    b = true ↔ ¬ Model s :=
  (ChoicePair.residual_exact out).trans (not_congr (sweep_exact unique).2)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.EdgeNeighborhood
