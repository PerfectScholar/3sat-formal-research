
import ResidualSemanticSupportChoiceMatchingNative

namespace CanonicalResidual.SemanticSupport.ChoiceMatching

open Cslib.Complexity Cslib.Algorithms.Lean.MaxFlow
open BipartitePerfectMatching (maximumMatching edgeSet)
set_option maxHeartbeats 1700000

def mates (p : Lists × List Choice) : List (Nat × Nat) :=
  maximumMatching (word p) (dimension p)

def choiceAt (p : Lists × List Choice) (es : List (Nat × Nat)) (i : Nat) : Choice :=
  p.2.getD ((es.find? (fun e => e.1 == i)).getD (i,0)).2 (0,0,false)

def representatives (rows : Lists) : List Choice :=
  let p := (rows,palette rows)
  let es := mates p
  (List.range rows.length).map (choiceAt p es)

theorem representatives_length (rows : Lists) : (representatives rows).length = rows.length := by
  simp [representatives]

private theorem full_left {rows : Lists} (feasible : Matchable rows) :
    matchedLeft (edgeSet (dimension (rows,palette rows)) (mates (rows,palette rows))) = Finset.univ := by
  let p := (rows,palette rows)
  let n := dimension p
  have good := (decideMatch_exact _).mpr feasible
  have no : ¬ (palette rows).length < rows.length := Nat.not_lt_of_ge (capacity feasible)
  have input : BipartitePerfectMatching.decider (word p) = true := by
    simpa [decideMatch,p,no] using good
  have perfect := (BipartitePerfectMatching.mem_iff_of_length_eq (word_length p)).mp
    (BipartitePerfectMatching.decider_eq_true_iff _ |>.mp input)
  obtain ⟨M,hM,count⟩ := (hasPerfectMatching_iff_exists_matching_card _).mp perfect
  have largest := BipartitePerfectMatching.isMaxMatching_maximumMatching (word p) n
  have atLeast := largest.2 M hM
  rw [count,Fintype.card_fin] at atLeast
  apply Finset.eq_univ_of_card
  change (matchedLeft (edgeSet n (maximumMatching (word p) n))).card = Fintype.card (Fin n)
  rw [card_matchedLeft largest.1]
  exact Nat.le_antisymm largest.1.card_le_card_left (by simpa only [Fintype.card_fin] using atLeast)

private theorem chosen_mate {rows : Lists} (feasible : Matchable rows)
    (i : Fin rows.length) :
    ∃ j : Fin (palette rows).length,
      ((mates (rows,palette rows)).find? (fun e => e.1 == i.val)) = some (i.val,j.val) ∧
        getElem (palette rows) j.val j.isLt ∈ rows[i.val] := by
  let p := (rows,palette rows)
  let n := dimension p
  let i' : Fin n := Fin.castLE (Nat.le_add_right ..) i
  have seen : i' ∈ matchedLeft (edgeSet n (mates p)) := full_left feasible ▸ Finset.mem_univ _
  obtain ⟨⟨a,b⟩,hb,eq⟩ := Finset.mem_image.mp seen
  have same : a = i' := eq
  subst a
  have present : (i.val,b.val) ∈ mates p := (BipartitePerfectMatching.mem_edgeSet).mp hb
  cases got : (mates p).find? (fun e => e.1 == i.val) with
  | none => exact ((List.find?_eq_none.mp got) _ present (by simp)).elim
  | some edge =>
    have eq : edge.1 = i.val := beq_iff_eq.mp (List.find?_some (p := fun (e : Nat × Nat) => e.1 == i.val) got)
    have used := List.mem_of_find?_eq_some got
    have below := BipartitePerfectMatching.lt_of_mem_maximumMatching used
    let j : Fin n := ⟨edge.2,below.2⟩
    have edge_mem : (i',j) ∈ edgeSet n (mates p) :=
      BipartitePerfectMatching.mem_edgeSet.mpr (by
        exact (Prod.ext eq rfl : edge = (i.val,j.val)) ▸ used)
    have check := (BipartitePerfectMatching.isMaxMatching_maximumMatching _ _).1.1 _ edge_mem
    rw [word_cell] at check
    change cell p i.val j.val = true at check
    simp only [cell,p,i.isLt,ite_true,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨hj,available⟩ := check
    refine ⟨⟨j.val,hj⟩,?_,?_⟩
    · exact congrArg some (show edge = (i.val,j.val) from Prod.ext eq rfl)
    · exact List.contains_iff_mem.mp (by
        rwa [List.getD_eq_getElem _ _ i.isLt,List.getD_eq_getElem _ _ hj] at available)

theorem representatives_fit {rows : Lists} (feasible : Matchable rows) (i : Fin rows.length) :
    (representatives rows).getD i.val (0,0,false) ∈ rows[i.val] := by
  obtain ⟨j,hit,used⟩ := chosen_mate feasible i
  have idx : i.val < (representatives rows).length := by simpa only [representatives_length] using i.isLt
  rw [List.getD_eq_getElem _ _ idx]
  simpa only [representatives,List.getElem_map,List.getElem_range,choiceAt,hit,Option.getD_some,
    List.getD_eq_getElem _ _ j.isLt] using used

theorem representatives_injective {rows : Lists} (feasible : Matchable rows) :
    Function.Injective (fun i : Fin rows.length => (representatives rows).getD i.val (0,0,false)) := by
  intro i j equal
  obtain ⟨a,ha,_⟩ := chosen_mate feasible i
  obtain ⟨b,hb,_⟩ := chosen_mate feasible j
  have ii : i.val < (representatives rows).length := by simpa only [representatives_length] using i.isLt
  have jj : j.val < (representatives rows).length := by simpa only [representatives_length] using j.isLt
  change (representatives rows).getD i.val (0,0,false) = (representatives rows).getD j.val (0,0,false) at equal
  rw [List.getD_eq_getElem _ _ ii,List.getD_eq_getElem _ _ jj] at equal
  have colors : (palette rows)[a.val] = (palette rows)[b.val] := by
    simpa only [representatives,List.getElem_map,List.getElem_range,choiceAt,ha,hb,Option.getD_some,
      List.getD_eq_getElem _ _ a.isLt,List.getD_eq_getElem _ _ b.isLt] using equal
  have ab : a.val = b.val := (List.nodup_dedup _).getElem_inj_iff.mp colors
  let p := (rows,palette rows)
  let n := dimension p
  have left : rows.length ≤ n := Nat.le_add_right ..
  have right : (palette rows).length ≤ n := Nat.le_add_left ..
  have m₁ : (Fin.castLE left i,Fin.castLE right a) ∈ edgeSet n (mates p) :=
    BipartitePerfectMatching.mem_edgeSet.mpr (List.mem_of_find?_eq_some ha)
  have m₂ : (Fin.castLE left j,Fin.castLE right a) ∈ edgeSet n (mates p) :=
    BipartitePerfectMatching.mem_edgeSet.mpr (by rw [show (Fin.castLE right a).val = b.val from ab]; exact List.mem_of_find?_eq_some hb)
  have same := (BipartitePerfectMatching.isMaxMatching_maximumMatching _ _).1.2.2 _ _ _ m₁ m₂
  have ids : (Fin.castLE left i).val = (Fin.castLE left j).val := congrArg Fin.val same
  exact Fin.ext ids

#print axioms representatives_fit
#print axioms representatives_injective

end CanonicalResidual.SemanticSupport.ChoiceMatching
