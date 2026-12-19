import ResidualConditionalHornRegionalDecision
import ResidualSeedDomainImplicationCoverEntry

namespace CanonicalResidual.SeedAutarky.Compact.GuardedRegions.PortTable

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (Names words words_names matching_word denial)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (deny)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def known (pins : Clause Nat) (ports : Names) : Clause Nat :=
  pins.filter fun l => ports.contains l.1

def free (pins : Clause Nat) (ports : Names) : Names :=
  ports.filter fun v => !((known pins ports).map Prod.fst).contains v

def feasible (os : List GuardImplicationTable.Oracle) (pins : Clause Nat) : Bool :=
  os.any fun o => ProjectedPins.Shared.check o pins

def build (pins : Clause Nat) (ports : Names) (bs : List (CNF Nat)) : CNF Nat :=
  let compiled := bs.map GuardImplicationTable.build
  ((words (free pins ports)).filter fun w => !(feasible compiled (known pins ports ++ w))).map deny

private theorem feasible_exact {bs : List (CNF Nat)}
    (width : ∀ b ∈ bs,∀ r ∈ b,r.length ≤ 2) (pins : Clause Nat) :
    feasible (bs.map GuardImplicationTable.build) pins = true ↔
      ∃ b ∈ bs, ∃ a : Nat → Bool,b.eval a = true ∧ ∀ l ∈ pins,a l.1 = l.2 := by
  rw [feasible,List.any_eq_true]
  constructor
  · rintro ⟨o,ho,yes⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ho
    exact ⟨b,hb,(ImplicationCover.check_model (width b hb) pins).mp yes⟩
  · rintro ⟨b,hb,yes⟩
    exact ⟨_,List.mem_map_of_mem hb,(ImplicationCover.check_model (width b hb) pins).mpr yes⟩

theorem build_width {pins : Clause Nat} {ports : Names} {bs : List (CNF Nat)}
    (small : (free pins ports).length ≤ 2) : ∀ r ∈ build pins ports bs,r.length ≤ 2 := by
  intro r hr
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  have len := congrArg List.length (words_names small (List.mem_filter.mp hw).1)
  exact ((List.length_map ..).trans_le (by simpa only [List.length_map] using len.trans_le small))

/-- A fixed port needs no truth-table coordinate. Only the remaining port values are tabulated. -/
theorem build_exact {pins : Clause Nat} {ports : Names} {bs : List (CNF Nat)}
    (width : ∀ b ∈ bs,∀ r ∈ b,r.length ≤ 2) (small : (free pins ports).length ≤ 2)
    (a : Nat → Bool) (fit : GuardAnchorChain.Fits pins a) :
    (build pins ports bs).eval a = true ↔
      ∃ b ∈ bs,∃ w : Nat → Bool,b.eval w = true ∧ ∀ v ∈ ports,w v = a v := by
  let fixed := known pins ports
  let unknown := free pins ports
  have good (l : Literal Nat) (hl : l ∈ fixed) : a l.1 = l.2 :=
    beq_iff_eq.mp (fit l (List.mem_filter.mp hl).1)
  constructor
  · intro model
    obtain ⟨word,listed,agrees⟩ := matching_word small a
    have yes : feasible (bs.map GuardImplicationTable.build) (fixed ++ word) = true := by
      cases h : feasible (bs.map GuardImplicationTable.build) (fixed ++ word)
      · have keep : word ∈ (words unknown).filter (fun word => !feasible (bs.map GuardImplicationTable.build)
          (fixed ++ word)) := List.mem_filter.mpr ⟨listed,by simp [h]⟩
        have row : deny word ∈ build pins ports bs := List.mem_map_of_mem keep
        exact ((denial a).mp ((CNF.eval_eq_true_iff ..).mp model _ row) agrees).elim
      · rfl
    obtain ⟨b,hb,w,localModel,replayed⟩ := (feasible_exact width (fixed ++ word)).mp yes
    refine ⟨b,hb,w,localModel,?_⟩
    intro v seen
    by_cases wasFixed : (fixed.map Prod.fst).contains v = true
    · obtain ⟨l,hl,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp wasFixed)
      exact eq ▸ ((replayed l (List.mem_append_left _ hl)).trans (good l hl).symm)
    · have off := Bool.eq_false_iff.mpr wasFixed
      have available : !((fixed.map Prod.fst).contains v) = true := by rw [off]; rfl
      have vFree : v ∈ free pins ports := List.mem_filter.mpr ⟨seen,available⟩
      have vWord : v ∈ word.map Prod.fst := (words_names small listed).symm ▸ vFree
      obtain ⟨l,hl,eq⟩ := List.mem_map.mp vWord
      exact eq ▸ ((replayed l (List.mem_append_right _ hl)).trans (agrees l hl).symm)
  · rintro ⟨b,hb,w,localModel,agrees⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨word,kept,rfl⟩ := List.mem_map.mp hr
    obtain ⟨listed,no⟩ := List.mem_filter.mp kept
    apply (denial a).mpr
    intro matched
    have replayed (l : Literal Nat) (hl : l ∈ fixed ++ word) : w l.1 = l.2 := by
      rcases List.mem_append.mp hl with knownLit | wordLit
      · have inside := List.contains_iff_mem.mp (List.mem_filter.mp knownLit).2
        exact (agrees _ inside).trans (good _ knownLit)
      · have inside : l.1 ∈ free pins ports := (words_names small listed) ▸ List.mem_map_of_mem wordLit
        exact (agrees _ (List.mem_filter.mp inside).1).trans (matched _ wordLit)
    have yes := (feasible_exact width (fixed ++ word)).mpr ⟨b,hb,w,localModel,replayed⟩
    have rejects : !(feasible (bs.map GuardImplicationTable.build) (fixed ++ word)) = true := no
    rw [yes] at rejects
    cases rejects

#print axioms build_width
#print axioms build_exact

end CanonicalResidual.SeedAutarky.Compact.GuardedRegions.PortTable
