import ModThreeResidueSelectionStructure
import ModThreeResidueLayoutExact
import ModThreePairMasksHornFast

/-! Choose a valid set of candidate pivots with 2-SAT. Clause variables
are pivot choices. Disjointness is checked between the two readouts
associated with each pair of candidates. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection

open Cslib.Logic.PL Cslib.Complexity
open Peel (reads Accepts)
open PlanePivot (tail)
open Prime.Threshold (maskOf paint zeroCheck)

set_option maxHeartbeats 2950000
set_option maxRecDepth 18500

def pairWords (rows : System) (j : Nat) : List Word :=
  [tail j (axes rows j).1,tail j (axes rows j).2]

def compatible (rows : System) (j k : Nat) : Bool :=
  (pairWords rows j).all (fun u => (pairWords rows k).all (fun v => u == v || separate u v))

def coverClauses : List Nat → CNF Nat
  | [j] => [[(j,true)]]
  | [j,k] => [[(j,true),(k,true)],[(j,false),(k,false)]]
  | _ => [[]]

def pairClauses (rows : System) (j k : Nat) : CNF Nat :=
  if compatible rows j k then [] else [[(j,false),(k,false)]]

def compile (n : Nat) (rows : System) : CNF Nat :=
  let cs := pivots n rows
  rows.flatMap (fun r => coverClauses (choices cs r)) ++
    cs.flatMap (fun j => cs.flatMap (pairClauses rows j))

def pick (n : Nat) (rows : System) (a : Nat → Bool) : List Nat := (pivots n rows).filter a

def select (n : Nat) (rows : System) : Option (List Nat) :=
  let f := compile n rows
  let guess := TwoSAT.chosenLiterals f
  if zeroCheck (paint guess f) then some (pick n rows (maskOf guess)) else none

def extract (rows : System) (js : List Nat) : ResidueReadouts.Input :=
  let ws := blockList rows js
  (ws,links rows js ws)

def solve (n : Nat) (rows : System) : Option Bool :=
  (select n rows).bind (fun js => ResidueReadouts.solve (extract rows js))

theorem disjoint_exact (rows : System) (js : List Nat) :
    disjoint (blockList rows js) = true ↔ ∀ j ∈ js,∀ k ∈ js,compatible rows j k = true := by
  have convert {u : Word} : u ∈ blockList rows js ↔ ∃ j ∈ js,u ∈ pairWords rows j := by
    simp only [blockList_exact,pairWords,List.mem_cons,List.not_mem_nil,or_false]
  simp only [compatible,disjoint,List.all_eq_true]
  constructor
  · intro h j hj k hk u hu v hv
    exact h u (convert.mpr ⟨j,hj,hu⟩) v (convert.mpr ⟨k,hk,hv⟩)
  · intro h u hu v hv
    obtain ⟨j,hj,uj⟩ := convert.mp hu
    obtain ⟨k,hk,vk⟩ := convert.mp hv
    exact h j hj k hk u uj v vk

theorem coverClauses_eval (xs : List Nat) (a : Nat → Bool) :
    (coverClauses xs).eval a = true ↔ xs.length ≤ 2 ∧ (xs.filter a).length = 1 := by
  rcases xs with _ | ⟨j,_ | ⟨k,_ | ⟨l,rest⟩⟩⟩
  · simp [coverClauses,CNF.eval_cons,Clause.eval_nil]
  · cases b : a j <;> simp [coverClauses,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,b]
  · cases b : a j <;> cases c : a k <;>
      simp [coverClauses,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,b,c]
  · simp [coverClauses,CNF.eval_cons,Clause.eval_nil]

theorem pairClauses_eval (rows : System) (j k : Nat) (a : Nat → Bool) :
    (pairClauses rows j k).eval a = true ↔ a j = true → a k = true → compatible rows j k = true := by
  cases c : compatible rows j k <;> cases x : a j <;> cases y : a k <;>
    simp [pairClauses,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,c,x,y]

theorem compile_width (n : Nat) (rows : System) : ∀ C ∈ compile n rows,C.length ≤ 2 := by
  intro C h
  rcases List.mem_append.mp h with inCover | inPairs
  · obtain ⟨r,_,used⟩ := List.mem_flatMap.mp inCover
    match eq : choices (pivots n rows) r with
    | [_,_] =>
      simp [coverClauses,eq] at used
      rcases used with rfl | rfl <;> simp
    | [] | [_] | _ :: _ :: _ :: _ => simp_all [coverClauses]
  · obtain ⟨j,_,extra⟩ := List.mem_flatMap.mp inPairs
    obtain ⟨k,_,used⟩ := List.mem_flatMap.mp extra
    cases e : compatible rows j k <;> simp_all [pairClauses]

private theorem choice_filters (n : Nat) (rows : System) (a : Nat → Bool) (r : Row) :
    (choices (pivots n rows) r).filter a = (pick n rows a).filter (reads r) := by
  simp [choices,pick,List.filter_filter,Bool.and_comm]

theorem compile_exact (n : Nat) (rows : System) (a : Nat → Bool) :
    (compile n rows).eval a = true ↔ Valid n rows (pick n rows a) := by
  simp only [compile,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff,
    coverClauses_eval,pairClauses_eval,choice_filters]
  constructor
  · rintro ⟨cover,pairs⟩
    have chooseOne : covered rows (pick n rows a) = true :=
      List.all_eq_true.mpr (fun r hr => beq_iff_eq.mpr (cover r hr).2)
    refine ⟨fun _ h => (List.mem_filter.mp h).1,chooseOne,(disjoint_exact _ _).mpr ?_⟩
    intro j hj k hk
    obtain ⟨h₁,a₁⟩ := List.mem_filter.mp hj
    obtain ⟨h₂,a₂⟩ := List.mem_filter.mp hk
    exact pairs j h₁ k h₂ a₁ a₂
  · intro valid
    refine ⟨fun r hr => ⟨row_at_most_two valid hr,beq_iff_eq.mp (List.all_eq_true.mp valid.2.1 r hr)⟩,?_⟩
    intro j hj k hk a₁ a₂
    exact (disjoint_exact _ _).mp valid.2.2 j (List.mem_filter.mpr ⟨hj,a₁⟩) k
      (List.mem_filter.mpr ⟨hk,a₂⟩)

private theorem covered_of_unique {rows : System} {js : List Nat} (nd : js.Nodup)
    (unique : ∀ r ∈ rows,∃ j ∈ js,reads r j = true ∧ ∀ k ∈ js,reads r k = true → k = j) :
    covered rows js = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨j,hj,read,only⟩ := unique r hr
  let hits := js.filter (reads r)
  have one : hits ⊆ [j] := by
    intro k hk
    obtain ⟨used,yes⟩ := List.mem_filter.mp hk
    exact List.mem_singleton.mpr (only k used yes)
  have hd : hits.Nodup := nd.filter _
  have max : hits.length ≤ 1 := hd.length_le_of_subset one
  have live : j ∈ hits := List.mem_filter.mpr ⟨hj,read⟩
  have positive : 0 < hits.length := List.length_pos_of_mem live
  exact beq_iff_eq.mpr (show hits.length = 1 by omega)

private theorem normalize_valid {n : Nat} {rows : System} {js : List Nat} (valid : Valid n rows js) :
    Valid n rows (pick n rows (js.contains ·)) := by
  let t := pick n rows (js.contains ·)
  have membership (j : Nat) : j ∈ t ↔ j ∈ js := by
    simp only [t,pick,List.mem_filter,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨valid.1 h,h⟩⟩
  refine ⟨fun j h => valid.1 ((membership j).mp h),?_,?_⟩
  · apply covered_of_unique ((pivots_nodup n rows).filter _)
    intro r hr
    obtain ⟨j,hj,reads,only⟩ := covered_exact valid.2.1 hr
    exact ⟨j,(membership j).mpr hj,reads,fun k hk seen => only k ((membership k).mp hk) seen⟩
  · apply (disjoint_exact _ _).mpr
    intro j hj k hk
    exact (disjoint_exact _ _).mp valid.2.2 j ((membership j).mp hj) k ((membership k).mp hk)

private theorem solver_agrees (n : Nat) (rows : System) :
    zeroCheck (paint (TwoSAT.chosenLiterals (compile n rows)) (compile n rows)) =
      TwoSAT.solve (compile n rows) := by
  have thin : (compile n rows).all (fun c => Decidable.decide (c.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun c used => decide_eq_true (compile_width n rows c used))
  rw [Prime.Threshold.paint_check,TwoSAT.solve,thin,Bool.true_and]
  rfl

theorem select_sound {n : Nat} {rows : System} {js : List Nat} (hit : select n rows = some js) :
    Valid n rows js := by
  unfold select at hit
  dsimp only at hit
  split at hit
  · rename_i good
    obtain rfl := (Option.some.inj hit).symm
    rw [Prime.Threshold.paint_check] at good
    exact (compile_exact _ _ _).mp good
  · simp at hit

theorem select_available (n : Nat) (rows : System) :
    (select n rows).isSome = true ↔ ∃ js,Valid n rows js := by
  constructor
  · intro found
    obtain ⟨js,h⟩ := Option.isSome_iff_exists.mp found
    exact ⟨js,select_sound h⟩
  · rintro ⟨js,valid⟩
    have model := (compile_exact n rows (js.contains ·)).mpr (normalize_valid valid)
    have found : TwoSAT.solve (compile n rows) = true :=
      (TwoSAT.solve_eq_true_iff _).mpr ⟨compile_width n rows,_,model⟩
    unfold select
    dsimp only
    rw [solver_agrees,found]
    rfl

theorem solve_exact {n : Nat} {rows : System} {b : Bool} (size : Width n rows)
    (hit : solve n rows = some b) : b = true ↔ Accepts n rows := by
  obtain ⟨js,selected,solved⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨subset,cover,safe⟩ := select_sound selected
  exact (ResidueReadouts.solve_exact solved).trans (selected_exact size subset cover safe)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Selection
