import ResidualCyclicWindowRelativeBinarySeparatorRankTripleSubbatch

/-! The largest removable subbatch justified by partial evidence at one cut. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleEvidence

open TernaryMixedRelation (Point Table points points_complete)
open TripleBatch (Group joined cell erased)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

/-- A point remains live until at least one region refutes it. -/
def live (gs : List Group) : Table :=
  ((joined gs).filter fun entry => entry.2 != some false).map Prod.fst

def selected (gs : List Group) : List Group := TripleSubbatch.compatible gs (live gs)

private theorem cell_blocked (gs : List Group) (p : Point) :
    cell gs p = some false ↔ ∃ g ∈ gs,g.2.2.contains p = true := by
  rw [← List.any_eq_true]
  unfold cell
  by_cases no : gs.any (fun g => g.2.2.contains p) = true
  · simp
  · rw [ite_eq_right no]
    constructor
    · split <;> intro wrong <;> contradiction
    · exact fun impossible => (no impossible).elim

theorem live_iff (gs : List Group) (p : Point) :
    (live gs).contains p = true ↔ ∀ g ∈ gs,g.2.2.contains p = false := by
  have form : live gs = points.filter (fun b => cell gs b != some false) := by
    simp [live,joined,List.filter_map,Function.comp_def]
  rw [form,List.contains_iff_mem,List.mem_filter]
  simp only [points_complete,true_and,bne_iff_ne]
  change ¬ cell gs p = some false ↔ _
  rw [cell_blocked]
  simp only [not_exists,not_and,Bool.not_eq_true]

theorem selected_iff {gs : List Group} {g : Group} :
    g ∈ selected gs ↔ g ∈ gs ∧ ∀ p,(live gs).contains p = true → g.2.1.contains p = true := by
  constructor
  · intro hit
    obtain ⟨used,good⟩ := List.mem_filter.mp hit
    refine ⟨used,fun p livePoint => ?_⟩
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good p (List.contains_iff_mem.mp livePoint))).1
  · rintro ⟨used,covers⟩
    refine List.mem_filter.mpr ⟨used,List.all_eq_true.mpr ?_⟩
    intro p inLive
    have hit := List.contains_iff_mem.mpr inLive
    exact Bool.and_eq_true_iff.mpr ⟨covers p hit,by rw [(live_iff gs p).mp hit g used]; rfl⟩

theorem selected_sublist (gs : List Group) : (selected gs).Sublist gs := List.filter_sublist

theorem selected_dominates {gs sub : List Group} (included : sub.Sublist gs)
    (known : TripleBatch.Encoding.complete (joined sub) = true) :
    sub.Sublist (selected gs) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨sub,included,(List.filter_eq_self.mpr ?_).symm⟩
  intro g used
  have fact : g ∈ selected gs := (selected_iff (gs := gs)).mpr ⟨included.subset used,?_⟩
  · exact (List.mem_filter.mp fact).2
  intro p alive
  have row : (p,cell sub p) ∈ joined sub := List.mem_map_of_mem (points_complete p)
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp known _ row)
  change cell sub p = some answer at found
  unfold cell at found
  have nobody : ¬ sub.any (fun arm => arm.2.2.contains p) = true := by
    intro bad
    obtain ⟨arm,member,h⟩ := List.any_eq_true.mp bad
    rw [(live_iff gs p).mp alive arm (included.subset member)] at h
    contradiction
  rw [ite_eq_right nobody] at found
  split at found
  · rename_i all
    exact List.all_eq_true.mp all g used
  · contradiction

def Coherent (gs : List Group) : Prop :=
  ∀ g ∈ gs,∀ p,g.2.1.contains p = true → g.2.2.contains p = false

def Completion (gs : List Group) (read : Group → Point → Bool) : Prop :=
  ∀ g ∈ gs,∀ p,(g.2.1.contains p = true → read g p = true) ∧
    (g.2.2.contains p = true → read g p = false)

def Uniform (gs chosen : List Group) : Prop :=
  ∃ summary : Point → Bool, ∀ read,Completion gs read → ∀ p,
    (∀ g ∈ gs,read g p = true) ↔
      summary p = true ∧ ∀ g ∈ gs,g ∉ chosen → read g p = true

/-- All compatible completions can share one summary exactly for these deletions. -/
theorem uniform_iff {gs chosen : List Group} (coherent : Coherent gs) (subset : chosen ⊆ gs) :
    Uniform gs chosen ↔ chosen ⊆ selected gs := by
  classical
  constructor
  · rintro ⟨summary,correct⟩ g used
    refine selected_iff.mpr ⟨subset used,?_⟩
    intro p alive
    by_contra no
    let optimistic (h : Group) (q : Point) := !h.2.2.contains q
    have high : Completion gs optimistic := by
      intro h member q
      exact ⟨fun yes => by unfold optimistic; rw [coherent h member q yes]; rfl,
        fun bad => by unfold optimistic; rw [bad]; rfl⟩
    have on (h : Group) (member : h ∈ gs) : optimistic h p = true := by
      unfold optimistic
      rw [(live_iff gs p).mp alive h member]
      rfl
    have allow := ((correct optimistic high p).mp on).1
    let low (h : Group) (q : Point) := if h = g ∧ q = p then false else optimistic h q
    have low_ok : Completion gs low := by
      intro h member q
      by_cases same : h = g ∧ q = p
      · obtain ⟨rfl,rfl⟩ := same
        exact ⟨fun yes => (no yes).elim,fun _ => by simp [low]⟩
      · have eq : low h q = optimistic h q := ite_eq_right same
        rw [eq]
        exact high h member q
    have kept (h : Group) (member : h ∈ gs) (retained : h ∉ chosen) : low h p = true := by
      have apart : h ≠ g := fun eq => retained (eq ▸ used)
      have eq : low h p = optimistic h p := ite_eq_right (fun agree => apart agree.1)
      rw [eq]
      exact on h member
    have contradiction_ := (correct low low_ok p).mpr ⟨allow,kept⟩ g (subset used)
    simp [low] at contradiction_
  · intro eligible
    refine ⟨(live gs).contains,fun read correct p => ?_⟩
    constructor
    · intro model
      refine ⟨(live_iff gs p).mpr (fun g used => ?_),fun g used _ => model g used⟩
      cases bad : g.2.2.contains p with
      | false => rfl
      | true =>
        have denied := (correct g used p).2 bad
        rw [model g used] at denied
        contradiction
    · rintro ⟨alive,kept⟩ g member
      by_cases used : g ∈ chosen
      · exact (correct g member p).1 ((selected_iff.mp (eligible used)).2 p alive)
      · exact kept g member used

#print axioms live_iff
#print axioms selected_dominates
#print axioms uniform_iff

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleEvidence
