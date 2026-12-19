import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionMatching
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Quotient

open SignedSharing (Source encForm)
open Merge (Edges Walk connected connected_exact Arc)
open IncidentEquality (Projection)
open IncidentEquality.Batch (aliases renameQuery representative representative_walk representative_min)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1750000

theorem rename_exact (q : Query) (es : Edges)
    (forced : ∀ a, Source q.1 a → a q.2.1 = true → a q.2.2 = false → Anchors.Respect es a) :
    Pinned (renameQuery q (aliases es)) ↔ Pinned q := by
  let ρ := representative es
  have view : Projection q (renameQuery q (aliases es)) ρ := ⟨rfl,rfl⟩
  have pins := view.pins
  constructor
  · rintro ⟨a,model,hi,lo⟩
    rw [pins] at hi lo
    exact ⟨a ∘ ρ,(view.source_exact a).mp model,hi,lo⟩
  · rintro ⟨a,model,hi,lo⟩
    have value (v : Nat) : a (ρ v) = a v :=
      (Anchors.path_equal (forced a model hi lo) (representative_walk es v)).symm
    have model' : Source q.1 (a ∘ ρ) :=
      (funext value : a ∘ ρ = a).symm ▸ model
    refine ⟨a,(view.source_exact a).mpr model',?_,?_⟩
    · rw [pins]
      exact (value _).trans hi
    · rw [pins]
      exact (value _).trans lo

def contract (q : Query) : Query := renameQuery q (aliases (prepare q).1)

theorem contract_exact (q : Query) : Pinned (contract q) ↔ Pinned q :=
  rename_exact q (prepare q).1 (fun _ model hi lo => ((preparation_exact hi lo).mp model).1)

def solve (cap : Nat) (q : Query) : Option Bool :=
  Options.solve cap (contract q)

theorem solve_sound {cap : Nat} {q : Query} {answer : Bool} (hit : solve cap q = some answer) :
    answer = true ↔ Pinned q :=
  (Options.solve_sound hit).trans (contract_exact q)

theorem solve_complete_at_cover {cap : Nat} {q : Query}
    (cover : ∃ es, Covers (prepare (contract q)).2 es ∧ es.length ≤ cap) :
    ∃ answer, solve cap q = some answer :=
  Options.solve_complete_at_cover cover

private abbrev B := encBool
private abbrev E := encPair encNat encNat
private abbrev G := encList E
private abbrev P := encPair E E
private abbrev L := encList P
private abbrev Q := encPair encForm E

section
attribute [local irreducible] prepare aliases renameQuery Options.solve

theorem contract_poly : ComputableInPolyTime contract Q Q := by
  change ComputableInPolyTime (fun q : Query => renameQuery q (aliases (prepare q).1)) Q Q
  have forced : ComputableInPolyTime (fun q : Query => (prepare q).1) Q G :=
    (fst G L).comp prepare_poly
  have names : ComputableInPolyTime (fun q : Query => aliases (prepare q).1) Q G :=
    IncidentEquality.Batch.aliases_poly.comp forced
  have input : ComputableInPolyTime (fun q : Query => (q,aliases (prepare q).1)) Q (encPair Q G) :=
    id'.prod names
  exact IncidentEquality.Batch.renameQuery_poly.comp input

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption B) :=
  (Options.solve_poly cap).comp contract_poly

end

def shared : Query := ([(4,2,6),(5,3,7),(4,5,5),(2,3,3)],0,1)
def rotated : Query := ([(6,2,4),(7,3,5),(4,5,5),(2,3,3)],0,1)

theorem control_supports :
    shared.1.map (fun r => (Pivot.rowNames r).toFinset) =
      rotated.1.map (fun r => (Pivot.rowNames r).toFinset) := by decide +kernel

private theorem disjoint_pairs {a b c d : Link}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Matching [(a,b),(c,d)] := by
  constructor
  · intro p used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact ab
    · exact cd
  · intro p hp q hq e first second
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · rcases first with h | h
      · rw [h] at second
        exact (second.elim ac ad).elim
      · rw [h] at second
        exact (second.elim bc bd).elim
    · rcases second with h | h
      · rw [h] at first
        exact (first.elim ac ad).elim
      · rw [h] at first
        exact (first.elim bc bd).elim
    · rfl

theorem controls_initial_matching : Matching (prepare shared).2 ∧ Matching (prepare rotated).2 := by
  constructor
  · change Matching [((2,4),(4,6)),((3,5),(5,7))]
    exact disjoint_pairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · change Matching [((2,6),(4,6)),((3,7),(5,7))]
    exact disjoint_pairs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def fixed : Edges := [(4,5),(2,3)]
private def label (x : Nat) : Nat := if x = 5 then 4 else if x = 3 then 2 else x

private theorem shared_fixed : (prepare shared).1 = fixed := rfl
private theorem rotated_fixed : (prepare rotated).1 = fixed := rfl

private theorem label_arc {x y : Nat} (h : Arc fixed x y) : label x = label y := by
  have one {x y : Nat} (h : (x,y) ∈ fixed) : label x = label y := by
    simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with eq | eq <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq <;> rfl
  exact h.elim one (fun opposite => (one opposite).symm)

private theorem label_walk {x y : Nat} (h : Walk fixed x y) : label x = label y := by
  induction h with
  | refl => rfl
  | tail _ arc ih => exact ih.trans (label_arc arc)

private theorem fixed_rep (x : Nat) : representative fixed x = label x := by
  have path : Walk fixed x (label x) := by
    by_cases first : x = 5
    · subst x
      exact Relation.ReflTransGen.single (.inr (by decide))
    · by_cases second : x = 3
      · subst x
        exact Relation.ReflTransGen.single (.inr (by decide))
      · have self : label x = x := by simp [label,first,second]
        rw [self]
        exact .refl
  have minimum := representative_min fixed path
  have same := label_walk (representative_walk fixed x)
  have small (y : Nat) : label y ≤ y := by
    by_cases a : y = 5
    · subst y
      decide
    · by_cases b : y = 3
      · subst y
        decide
      · simp [label,a,b]
  exact Nat.le_antisymm minimum (same ▸ small (representative fixed x))

theorem shared_contract : contract shared = ([(4,2,6),(4,2,7),(4,4,4),(2,2,2)],0,1) := by
  unfold contract
  rw [shared_fixed]
  change (shared.1.map (Pivot.rename (representative fixed)),representative fixed 0,representative fixed 1) = _
  simp only [fixed_rep]
  rfl

theorem rotated_contract : contract rotated = ([(6,2,4),(7,2,4),(4,4,4),(2,2,2)],0,1) := by
  unfold contract
  rw [rotated_fixed]
  change (rotated.1.map (Pivot.rename (representative fixed)),representative fixed 0,representative fixed 1) = _
  simp only [fixed_rep]
  rfl

theorem shared_cover : Covers (prepare (contract shared)).2 [(2,4)] := by
  rw [shared_contract]
  intro c hc
  change c ∈ [((2,4),(4,6)),((2,4),(4,7))] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> exact .inl (by simp)

theorem controls : Options.solve 1 shared = none ∧ Options.solve 1 rotated = none ∧
    solve 1 shared = some true ∧ solve 1 rotated = none := by
  have apart : connected fixed 0 1 = false :=
    Bool.eq_false_iff.mpr (fun h => Nat.noConfusion (label_walk ((connected_exact ..).mp h)))
  have oldShared : Options.solve 1 shared = none := by
    change (if connected (prepare shared).1 0 1 then some false else
      (findCover 1 (prepare shared).2).map (useCover 1 (snapshot shared))) = none
    rw [shared_fixed,apart]
    rfl
  have oldRotated : Options.solve 1 rotated = none := by
    change (if connected (prepare rotated).1 0 1 then some false else
      (findCover 1 (prepare rotated).2).map (useCover 1 (snapshot rotated))) = none
    rw [rotated_fixed,apart]
    rfl
  have newRotated : Options.solve 1 (contract rotated) = none := by
    rw [rotated_contract]
    have off : connected [] 0 1 = false := by
      apply Bool.eq_false_iff.mpr
      intro joined
      have no := walk_mono (g := []) (h := fixed) (by simp) ((connected_exact ..).mp joined)
      exact Nat.noConfusion (label_walk no)
    let rotatedBody : Query := ([(6,2,4),(7,2,4),(4,4,4),(2,2,2)],0,1)
    change (if connected [] 0 1 then some false else
      (findCover 1 [((2,6),(4,6)),((2,7),(4,7))]).map (useCover 1 (snapshot rotatedBody))) = none
    rw [off]
    rfl
  have sat : Pinned shared := by
    refine ⟨fun x => x == 0,?_,rfl,rfl⟩
    intro r used
    change r ∈ [(4,2,6),(5,3,7),(4,5,5),(2,3,3)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> exact .inl rfl
  obtain ⟨answer,hit⟩ := solve_complete_at_cover (q := shared) (cap := 1) ⟨_,shared_cover,by decide⟩
  rw [(solve_sound hit).mpr sat] at hit
  exact ⟨oldShared,oldRotated,hit,newRotated⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Quotient
