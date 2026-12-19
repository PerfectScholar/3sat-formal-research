import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBoardBasis
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegions

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis.Fixture

open SignedSharing (Form Triple)
open Cslib.Logic.PL
open Ports (Ends Names)

set_option maxHeartbeats 900000

def link (x y : Nat) : Cslib.Logic.PL.Clause Nat := [(x,false),(y,true)]

def labels : Names := List.range 6
def dense : CNF Nat := labels.flatMap fun x => (labels.filter (fun y => x < y)).map (link x)
def chain : CNF Nat := (List.range 5).map fun x => link x (x+1)
def rows : Form := [(0,1,2),(3,4,5)]
def state : State := (dense,rows)

attribute [local irreducible] MixedRegion.pick BinaryBasis.reduce Ports.parts Ports.flood

private theorem link_eval (a : Nat → Bool) (x y : Nat) :
    (link x y).eval a = true ↔ (a x = true → a y = true) := by
  cases l : a x <;> cases r : a y <;>
    simp [link,Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Clause.eval_nil,Literal.eval,l,r]

private theorem in_dense {x y : Nat} (below : y < 6) (forward : x < y) :
    link x y ∈ dense :=
  List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (forward.trans below),
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr below,decide_eq_true forward⟩)⟩

private theorem dense_case {r : Cslib.Logic.PL.Clause Nat} (used : r ∈ dense) :
    ∃ x y, x < y ∧ y < 6 ∧ r = link x y := by
  obtain ⟨x,_,others⟩ := List.mem_flatMap.mp used
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp others
  obtain ⟨inside,forward⟩ := List.mem_filter.mp m
  exact ⟨x,y,of_decide_eq_true forward,List.mem_range.mp inside,rfl⟩

theorem wide : Width state := by
  intro r used
  obtain ⟨_,_,_,_,rfl⟩ := dense_case used
  exact le_rfl

private theorem adjacent {j : Nat} (jBound : j < 5) : link j (j+1) ∈ chain :=
  List.mem_map_of_mem (List.mem_range.mpr jBound)

private theorem chain_path {a : Nat → Bool} (model : chain.eval a = true) {x y : Nat}
    (forward : x ≤ y) (bound : y < 6) : a x = true → a y = true := by
  induction forward with
  | refl => exact id
  | @step z order ih =>
    exact fun given => (link_eval a z (z+1)).mp
      ((CNF.eval_eq_true_iff ..).mp model _ (adjacent (by omega))) (ih (by omega) given)

def gap (j v : Nat) : Bool := Decidable.decide (v = j ∨ j+2 ≤ v)

private theorem gap_misses (j : Nat) : (link j (j+1)).eval (gap j) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have f := (link_eval (gap j) j (j+1)).mp yes
  simp [gap] at f <;> omega

private theorem gap_preserves {r : Cslib.Logic.PL.Clause Nat} {j : Nat}
    (rIn : r ∈ dense) (other : r ≠ link j (j+1)) : r.eval (gap j) = true := by
  obtain ⟨x,y,forward,_,rfl⟩ := dense_case rIn
  apply (link_eval ..).mpr
  intro yes
  simp only [gap,decide_eq_true_eq] at yes ⊢
  have notBoth : ¬(x = j ∧ y = j+1) := fun ⟨hx,hy⟩ => other (by rw [hx,hy])
  omega

theorem each_adjacent_kept {j : Nat} (jBound : j < 5) : link j (j+1) ∈ BinaryBasis.reduce dense := by
  by_contra absent
  have live : (BinaryBasis.reduce dense).eval (gap j) = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r used => gap_preserves ((BinaryBasis.reduce_sublist _).subset used)
      (fun same => absent (same ▸ used))
  have whole := (BinaryBasis.reduce_eval dense wide (gap j)).symm.trans live
  have impossible := (CNF.eval_eq_true_iff ..).mp whole _
    (in_dense (x := j) (y := j+1) (by omega) (by omega))
  rw [gap_misses] at impossible
  contradiction

theorem retained_is_adjacent {r : Cslib.Logic.PL.Clause Nat} (used : r ∈ BinaryBasis.reduce dense) :
    r ∈ chain := by
  obtain ⟨x,y,forward,bound,rfl⟩ := dense_case ((BinaryBasis.reduce_sublist _).subset used)
  by_cases next : y = x+1
  · rw [next]
    exact adjacent (by omega)
  · obtain ⟨a,board,failed⟩ := BinaryBasis.reduce_witness dense wide used
    have good : chain.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c inChain
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp inChain
      have unequal : link i (i+1) ≠ link x y := by
        intro same
        simp only [link,List.cons.injEq,Prod.mk.injEq,and_true] at same
        omega
      exact (CNF.eval_eq_true_iff ..).mp board _
        (BinaryBasis.mem_without.mpr ⟨each_adjacent_kept (List.mem_range.mp m),unequal⟩)
    have implied := (link_eval ..).mpr (chain_path good (Nat.le_of_lt forward) bound)
    rw [failed] at implied
    contradiction

theorem no_units : UnitGround.learn dense = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l listed
  have model (bit : Bool) : dense.eval (fun _ => bit) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨x,y,_,_,rfl⟩ := dense_case used
    exact (link_eval ..).mpr id
  have forced := (UnitGround.learn_exact wide l).mp listed |>.2
  have b := (forced _ (model false)).trans (forced _ (model true)).symm
  contradiction

private theorem everywhere_adjacent {a b : Nat} (hA : a ∈ Pivot.names rows) (hB : b ∈ Pivot.names rows)
    (apart : a ≠ b) (inside : a ∈ s) {p : Ends}
    (off : b ≠ p.1 ∧ b ≠ p.2) (part : s ∈ Ports.parts (MixedRegion.geometry state) p) : b ∈ s := by
  have bounds : Pivot.names rows = labels := by decide +kernel
  rw [bounds] at hA hB
  have ban : b ∉ MixedRegion.ports p := fun yes =>
    ((MixedRegion.ports_exact ..).mp yes).elim off.1 off.2
  have hA' := List.mem_range.mp hA
  have hB' := List.mem_range.mp hB
  by_cases order : a < b
  · have r : link a b ∈ MixedRegion.localBoard state s :=
      List.mem_filter.mpr ⟨in_dense hB' order,
        (MixedRegion.sees_exact ..).mpr ⟨(a,false),by simp [link],inside⟩⟩
    exact (MixedRegion.board_closed part r (l := (b,true)) (by simp [link])).resolve_right ban
  · have r : link b a ∈ MixedRegion.localBoard state s :=
      List.mem_filter.mpr ⟨in_dense hA' (by omega),
        (MixedRegion.sees_exact ..).mpr ⟨(a,true),by simp [link],inside⟩⟩
    exact (MixedRegion.board_closed part r (l := (b,false)) (by simp [link])).resolve_right ban

theorem dense_refuses : MixedRegion.pick 2 state = none := by
  cases result : MixedRegion.pick 2 state with
  | none => rfl
  | some hit =>
    obtain ⟨p,s⟩ := hit
    obtain ⟨part,live,small⟩ := MixedRegion.pick_spec result
    have one : Ports.body rows s ≠ [] := live
    obtain ⟨r,localRow⟩ := List.exists_mem_of_ne_nil _ one
    obtain ⟨raw,seen⟩ := List.mem_filter.mp localRow
    obtain ⟨x,used,inside⟩ := (Ports.touches_exact ..).mp seen
    have allRaw : x ∈ Pivot.names rows := List.mem_flatMap.mpr ⟨r,raw,used⟩
    let keys := (MixedRegion.packet state p s).2.2
    let cut : Finset Nat := {p.1,p.2}
    have everywhere : (Pivot.names rows).toFinset ⊆ keys.toFinset ∪ cut := by
      intro y hy
      have name : y ∈ Pivot.names rows := List.mem_toFinset.mp hy
      apply Finset.mem_union.mpr
      by_cases apart : y ∈ cut
      · exact .inr apart
      · apply Or.inl
        have outside : y ≠ p.1 ∧ y ≠ p.2 := by simpa [cut] using apart
        have yInside : y ∈ s := by
          by_cases eq : y = x
          · exact eq ▸ inside
          · exact everywhere_adjacent allRaw name (Ne.symm eq) inside outside part
        obtain ⟨t,inRaw,appears⟩ := List.mem_flatMap.mp name
        have touched : t ∈ Ports.body rows s :=
          List.mem_filter.mpr ⟨inRaw,(Ports.touches_exact ..).mpr ⟨y,appears,yInside⟩⟩
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t,touched,appears⟩),List.contains_iff_mem.mpr yInside⟩)
    have many : (Pivot.names rows).toFinset.card = 6 := by decide
    have atMost := (Finset.card_le_card everywhere).trans (Finset.card_union_le _ _)
    have balance : cut.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have sourceKeys := List.toFinset_card_le keys
    change keys.length ≤ 2 at small
    omega

private def cut : Ends := (2,3)
private def smallNames : Names := [0,1]

private theorem small_component {s : State} (raw : s.2 = rows) (frame : s.1 ⊆ chain) :
    IncidentEquality.LinearImage.IsolatedNames (MixedRegion.geometry s,cut) cut (· ∈ smallNames) := by
  have left (v : Nat) (inside : v ∈ smallNames) : v ≠ cut.1 ∧ v ≠ cut.2 := by
    simp only [smallNames,cut,List.mem_cons,List.not_mem_nil,or_false] at *
    omega
  refine ⟨left,left,fun r hr x hx inside y hy => ?_⟩
  have subset : MixedRegion.geometry s ⊆ MixedRegion.geometry (chain,rows) := by
    intro t used
    rcases List.mem_append.mp used with old | added
    · exact List.mem_append_left _ (raw ▸ old)
    · obtain ⟨c,uses,brand⟩ := List.mem_flatMap.mp added
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,frame uses,brand⟩)
  have certified : ∀ r ∈ MixedRegion.geometry (chain,rows),
      ∀ x ∈ Pivot.rowNames r, x ∈ smallNames →
        ∀ y ∈ Pivot.rowNames r, y ∈ smallNames ∨ y = cut.1 ∨ y = cut.2 := by decide +kernel
  exact certified r (subset hr) x hx inside y hy

theorem compact_recognizes : (MixedRegion.pick 2 (compact state)).isSome = true := by
  let s := compact state
  have current : s.2 = rows := rfl
  have retained : s.1 ⊆ chain := fun _ h => retained_is_adjacent h
  have partWitness : 0 ∈ Ports.interiorNames (MixedRegion.geometry s) cut := by
    have live : ((0,1,2) : Triple) ∈ s.2 := by rw [current]; decide
    exact Ports.mem_interiorNames.mpr ⟨List.mem_flatMap.mpr
      ⟨(0,1,2),List.mem_append_left _ live,by decide⟩,by decide,by decide⟩
  let block := Ports.flood (Ports.interiorGraph (MixedRegion.geometry s) cut)
    (Ports.interiorNames (MixedRegion.geometry s) cut) 0
  have part : block ∈ Ports.parts (MixedRegion.geometry s) cut :=
    Ports.parts_exact.mpr ⟨0,partWitness,rfl⟩
  have inside : (0 : Nat) ∈ block := Ports.flood_exact.mpr ⟨partWitness,.refl⟩
  have within : block ⊆ smallNames := (small_component current retained).flood_subset (by decide)
  have row : ((0,1,2) : Triple) ∈ Ports.body s.2 block := List.mem_filter.mpr
    ⟨by rw [current]; decide,(Ports.touches_exact ..).mpr ⟨0,by decide,inside⟩⟩
  have live : (MixedRegion.packet s cut block).1.2 ≠ [] := by
    intro empty
    change ((0,1,2) : Triple) ∈ (MixedRegion.packet s cut block).1.2 at row
    rw [empty] at row
    exact List.not_mem_nil row
  let witnessKeys := MixedRegion.rawKeys (Ports.body s.2 block) block
  have keySub : witnessKeys ⊆ smallNames := fun _ h =>
    within (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
  have nodup : witnessKeys.Nodup := List.filter_sublist.nodup (List.nodup_dedup _)
  have fits : witnessKeys.length ≤ 2 := nodup.length_le_of_subset keySub
  have correct : MixedRegion.qualifies 2 s cut block = true := by
    exact Bool.and_eq_true_iff.mpr ⟨by simpa using live,decide_eq_true fits⟩
  have offered : cut ∈ RegionPeel.portPairs (Projected.keys s) := by
    apply RegionPeel.portPairs_exact.mpr
    refine ⟨List.mem_dedup.mpr (List.mem_append_right _ ?_),
      List.mem_dedup.mpr (List.mem_append_right _ ?_)⟩
    all_goals rw [current]; decide
  change (MixedRegion.pick 2 s).isSome = true
  cases result : MixedRegion.pick 2 s with
  | some x => rfl
  | none =>
    unfold MixedRegion.pick at result
    have fail := List.findSome?_eq_none_iff.mp result cut offered
    unfold MixedRegion.pairPick at fail
    cases one : (Ports.parts (MixedRegion.geometry s) cut).find? (MixedRegion.qualifies 2 s cut)
    · exact (List.find?_eq_none.mp one _ part correct).elim
    · simp [one] at fail

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis.Fixture
