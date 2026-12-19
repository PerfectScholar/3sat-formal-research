import ResidualPaddedSelector

/-! A freely chosen link budget leaves all affine consequences unchanged, including those on auxiliaries. -/
namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineDenialFusion (Query)

def Spare (r : Nat) (f chosen : CNF Nat) : Prop :=
  ∀ p ∈ f.zipIdx, ∃ k<r, link r p k ∉ chosen

private theorem separate (r : Nat) (p : Clause Nat × Nat) : Function.Injective (link r p) := by
  intro i j eq
  have hv : selectVar r p.2 i = selectVar r p.2 j := congrArg (fun c : Clause Nat => (c.headD (0,false)).1) eq
  unfold selectVar key at hv
  omega

theorem spare_of_budget {r : Nat} {f chosen : CNF Nat} (short : chosen.length < r) : Spare r f chosen := by
  intro p _
  by_contra absent
  push Not at absent
  have all : blockLinks r p ⊆ chosen := by
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact absent i (List.mem_range.mp hi)
  have nd : (blockLinks r p).Nodup := (List.nodup_range).map (separate r p)
  have sizes := nd.length_le_of_subset all
  simp [blockLinks] at sizes
  omega

private theorem pivotExists {r : Nat} {f chosen : CNF Nat} (spare : Spare r f chosen) :
    ∃ pivot : Nat → Nat, ∀ p ∈ f.zipIdx, pivot p.2 < r ∧ link r p (pivot p.2) ∉ chosen := by
  have indexed (i : Nat) (h : i<f.length) : (f.getD i [],i) ∈ f.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_eq_getElem h,List.getD_eq_getElem _ _ h]
  let pivot (i : Nat) := if h : i<f.length then Classical.choose (spare _ (indexed i h)) else 0
  refine ⟨pivot,fun p hp => ?_⟩
  obtain ⟨i,shape⟩ := List.mem_zipIdx' hp
  have eq : (f.getD p.2 [],p.2) = p := Prod.ext ((List.getD_eq_getElem _ _ i).trans shape.symm) rfl
  unfold pivot
  rw [dite_eq_left i]
  generalize id : Classical.choose (spare _ (indexed p.2 i)) = k
  have data := Classical.choose_spec (spare _ (indexed p.2 i))
  rw [id,eq] at data
  exact data

private def repair (r pivot : Nat) (data : Nat → Bool) : Nat → Bool := fun k =>
  data k + if k = pivot then !prefixParity data r else false

private theorem repair_odd (r pivot : Nat) (data : Nat → Bool) (has : pivot < r) :
    prefixParity (repair r pivot data) r = true := by
  change prefixParity (fun k => data k + (if k = pivot then !prefixParity data r else false)) r = true
  rw [prefix_add,prefix_one,ite_eq_left has]
  cases prefixParity data r <;> decide

private theorem repair_other (r pivot : Nat) (data : Nat → Bool) {k : Nat} (other : k ≠ pivot) :
    repair r pivot data k = data k := by
  simp [repair,other,show (false : Bool) = 0 by rfl]

private theorem allocation_cancels (u sign : Bool) :
    u + (u && decide (sign = false)) + (u && decide (sign = true)) = false := by
  cases u <;> cases sign <;> decide

theorem spare_three_models {r : Nat} {f chosen : CNF Nat} (sub : chosen ⊆ (encode r f).2)
    (spare : Spare r f chosen) {a : Assignment} (board : (encode r f).1.Holds a) :
    ∃ b c d : Assignment, AffineUnitPropagation.Holds ((encode r f).1,chosen) b ∧
      AffineUnitPropagation.Holds ((encode r f).1,chosen) c ∧
      AffineUnitPropagation.Holds ((encode r f).1,chosen) d ∧ (fun v => b v+c v+d v) = a := by
  obtain ⟨pivot,selected⟩ := pivotExists spare
  let allocate (sign : Bool) (i k : Nat) := a (selectVar r i k) && decide ((pickLiteral (f.getD i []) k).2 = sign)
  let side (sign : Bool) := assemble r (fun _ => sign) (fun i => repair r (pivot i) (allocate sign i))
  have boardSide (sign : Bool) : (encode r f).1.Holds (side sign) :=
    assembled_board _ _ _ _ (fun p hp => repair_odd _ _ _ (selected p hp).1)
  have selectedBit (sign : Bool) (p : Clause Nat × Nat) (hp : p ∈ f.zipIdx) (k : Nat) (hk : k<r)
      (mem : link r p k ∈ chosen) : side sign (selectVar r p.2 k) =
        (a (selectVar r p.2 k) && decide ((pickLiteral p.1 k).2 = sign)) := by
    have notPivot : k ≠ pivot p.2 := fun same => (selected p hp).2 (same ▸ mem)
    obtain ⟨i,shape⟩ := List.mem_zipIdx' hp
    have clause : f.getD p.2 [] = p.1 := (List.getD_eq_getElem _ _ i).trans shape.symm
    unfold side
    rw [assemble_select _ _ _ _ _ (Nat.le_of_lt hk),repair_other _ _ _ notPivot]
    simp only [allocate,clause]
  have sideHolds (sign : Bool) : AffineUnitPropagation.Holds ((encode r f).1,chosen) (side sign) := by
    refine ⟨boardSide sign,(chosen_links_exact sub (side sign)).mpr ?_⟩
    intro p hp k hk mem on
    have eq : side sign ∘ sourceVar = fun _ => sign := assemble_source _ _ _
    have active := (selectedBit sign p hp k hk mem).symm.trans on
    have value := of_decide_eq_true (Bool.and_eq_true_iff.mp active).2
    rw [eq,Literal.eval_eq_true_iff]
    exact value.symm
  let d : Assignment := fun v => a v + side false v + side true v
  have hdF := AffineWidthTwo.mix3 board (boardSide false) (boardSide true)
  refine ⟨side false,side true,d,sideHolds false,sideHolds true,⟨hdF,(chosen_links_exact sub d).mpr ?_⟩,?_⟩
  · intro p hp k hk mem on
    have off : d (selectVar r p.2 k) = false := by
      change a (selectVar r p.2 k) + side false (selectVar r p.2 k) + side true (selectVar r p.2 k) = false
      rw [selectedBit false p hp k hk mem,selectedBit true p hp k hk mem]
      exact allocation_cancels _ _
    exact Bool.noConfusion (on.symm.trans off)
  · funext v
    change side false v + side true v + (a v + side false v + side true v) = a v
    cases a v <;> cases side false v <;> cases side true v <;> decide

theorem spare_blind {r : Nat} {f chosen : CNF Nat} (sub : chosen ⊆ (encode r f).2) (spare : Spare r f chosen)
    (G : Equations) : (∀ a : Assignment, (encode r f).1.Holds a → chosen.eval a = true → G.Holds a) ↔
        ∀ a : Assignment, (encode r f).1.Holds a → G.Holds a := by
  refine ⟨?_,fun known a h _ => known a h⟩
  intro known a board
  obtain ⟨b,c,d,hb,hc,hd,same⟩ := spare_three_models sub spare board
  exact same ▸ AffineWidthTwo.mix3 (known b hb.1 hb.2) (known c hc.1 hc.2) (known d hd.1 hd.2)

def Blind (q : Query) (budget : Nat) : Prop :=
  ∀ chosen ⊆ q.2, chosen.length ≤ budget → ∀ G : Equations,
    (∀ a : Assignment, q.1.Holds a → chosen.eval a = true → G.Holds a) ↔
      ∀ a : Assignment, q.1.Holds a → G.Holds a

theorem encode_blind (r budget : Nat) (short : budget < r) (f : CNF Nat) : Blind (encode r f) budget := by
  intro chosen sub count G
  exact spare_blind sub (spare_of_budget (count.trans_lt short)) G

def Learn (ordinary : CNF Nat) (budget : Nat) (before after : Equations) : Prop :=
  ∃ chosen : CNF Nat, ∃ added : Equations,
    chosen ⊆ ordinary ∧ chosen.length ≤ budget ∧
      (∀ a : Assignment, before.Holds a → chosen.eval a = true → added.Holds a) ∧ after = added ++ before

theorem blind_learning (q : Query) (budget : Nat) (blind : Blind q budget) {after : Equations}
    (trace : Relation.ReflTransGen (Learn q.2 budget) q.1 after) : AffineWidthTwo.Equivalent after q.1 := by
  induction trace with
  | refl => exact fun _ => Iff.rfl
  | tail _ learn ih =>
    obtain ⟨ls,newRows,sub,cap,sound,rfl⟩ := learn
    have prior := (blind ls sub cap newRows).mp (fun a board => sound a ((ih a).mpr board))
    intro a
    simp only [AffineSystem.Holds,List.forall_mem_append]
    exact ⟨fun h => (ih a).mp h.2,fun h => ⟨prior a h,(ih a).mpr h⟩⟩

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.spare_three_models
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.encode_blind
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Padded.blind_learning
