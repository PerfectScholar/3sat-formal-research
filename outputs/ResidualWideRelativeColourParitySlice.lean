import ResidualWideRelativeColourAffineRank

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets (separate)

set_option maxHeartbeats 1250000

def colourSites (code : Nat ↪ Nat) (vertices : List Nat) : Names :=
  vertices.flatMap fun v => (scope v).map code

theorem colour_sites_key (code : Nat ↪ Nat) (vertices : List Nat) (v : Nat) (c : Color) :
    code (key v c) ∈ colourSites code vertices ↔ v ∈ vertices := by
  constructor
  · intro h
    obtain ⟨w,hw,used⟩ := List.mem_flatMap.mp h
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp used
    have owner := scope_disjoint (in_scope v c) (code.injective eq ▸ hn)
    exact owner.symm ▸ hw
  · intro h
    exact List.mem_flatMap.mpr ⟨v,h,List.mem_map_of_mem (in_scope v c)⟩

def splice (sites : Names) (base a : Nat → Bool) (n : Nat) : Bool :=
  if sites.contains n then a n else base n

def ParitySlice (code : Nat ↪ Nat) (vertices : Names) (base : Nat → Bool) (rows : XORSAT.System) : Prop :=
  ∀ a,rows.Holds (splice (colourSites code vertices) base a) ↔ (parityBoard code (vertices,[])).Holds a

theorem equation_agrees {e : AffineEquation Nat} {a b : Nat → Bool} (same : ∀ n ∈ e.vars,a n = b n) :
    e.Holds a ↔ e.Holds b := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left same]

theorem board_agrees {code : Nat ↪ Nat} {vertices : Names} {a b : Nat → Bool}
    (same : ∀ n ∈ colourSites code vertices,a n = b n) :
    (parityBoard code (vertices,[])).Holds a ↔ (parityBoard code (vertices,[])).Holds b := by
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact equation_agrees (fun n hn => same n (List.mem_flatMap.mpr ⟨v,hv,hn⟩))

theorem slice_project {code : Nat ↪ Nat} {vertices : Names} {base : Nat → Bool} {s : State}
    (slice : ParitySlice code vertices base s.1) (live : colourSites code vertices ⊆ s.2.vars)
    (implied : ∀ a,s.1.Holds a → (parityBoard code (vertices,[])).Holds a) :
    ParitySlice code vertices base (AffineRelativeBasis.project s).1 := by
  intro a
  change (AffineRows.project s.1 (AffineAbsorption.hidden (s,[]))).Holds
    (splice (colourSites code vertices) base a) ↔ _
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨w,agrees,valid⟩
    apply (board_agrees (a := w) (b := a) ?_).mp (implied _ valid)
    intro n hn
    have stays : n ∉ AffineAbsorption.hidden (s,[]) := by
      have hv := live hn
      simp [AffineAbsorption.hidden,hv]
    simpa [splice,hn] using agrees n stays
  · intro h
    exact ⟨_,fun _ _ => rfl,(slice _).mpr h⟩

private def frozen (sites : Names) (base : Nat → Bool) (e : AffineEquation Nat) : AffineEquation Nat :=
  ⟨e.vars.filter sites.contains,e.rhs + ((e.vars.filter fun n => !sites.contains n).map base).sum⟩

private theorem sum_splice (sites : Names) (base a : Nat → Bool) (ns : Names) :
    (ns.map (splice sites base a)).sum = ((ns.filter sites.contains).map a).sum +
      ((ns.filter fun n => !sites.contains n).map base).sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    cases h : sites.contains n <;>
      simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,splice,h,Bool.false_eq_true,
        Bool.not_false,Bool.not_true,ite_false,ite_true] <;> ac_rfl

private theorem frozen_exact (sites : Names) (base a : Nat → Bool) (e : AffineEquation Nat) :
    (frozen sites base e).Holds a ↔ e.Holds (splice sites base a) := by
  simp only [frozen,AffineEquation.Holds,sum_splice]
  generalize ((e.vars.filter sites.contains).map a).sum = x
  generalize ((e.vars.filter fun n => !sites.contains n).map base).sum = y
  cases x <;> cases y <;> cases e.rhs <;> decide

theorem parity_slice_rank {code : Nat ↪ Nat} {vertices : Names} {base : Nat → Bool} {rows : XORSAT.System}
    (unique : vertices.Nodup) (slice : ParitySlice code vertices base rows) : vertices.length ≤ rows.length := by
  have exact_ (a : Nat → Bool) : AffineSystem.Holds (rows.map (frozen (colourSites code vertices) base)) a ↔
      (parityBoard code (vertices,[])).Holds a := by
    simpa only [AffineSystem.Holds,List.forall_mem_map,frozen_exact] using slice a
  simpa only [List.length_map] using parity_board_rank_lower (g := (vertices,[])) unique exact_

theorem separate_preserves_slice {code : Nat ↪ Nat} {vertices : Names} {base : Nat → Bool} {s : State}
    (slice : ParitySlice code vertices base s.1) : ParitySlice code vertices base (separate s).1 := by
  intro a
  refine Iff.trans ?_ (slice a)
  unfold separate
  dsimp only
  apply AffineRelativeBasis.select_exact
  intro e he
  have narrow : e ∈ AffineWidthTwo.consequences s.1 :=
    List.mem_reverse.mp ((AffineRelativeBasis.select_sublist [] (AffineWidthTwo.consequences s.1)).subset he)
  obtain ⟨w,fit,agrees⟩ := parity_board_extends_two code (vertices,[]) (AffineWidthTwo.consequences_narrow _ _ narrow) a
  have yes := AffineWidthTwo.consequences_sound ((slice w).mpr fit) e narrow
  apply (equation_agrees (a := splice (colourSites code vertices) base w) (b := splice (colourSites code vertices) base a) ?_).mp yes
  intro n hn
  by_cases h : n ∈ colourSites code vertices <;> simp [splice,h,agrees n hn]

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
