import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCostTable
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitEnumeration
import CslibFrontier.Tactic.EncLen

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2200000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev O := encOption N
abbrev encCostTable := encList O
abbrev encCutChoice := encPair N (encPair N N)
abbrev encCutChoices := encList encCutChoice
abbrev encBoundChoices := encPair U encCutChoices
abbrev encSplitCheck := encPair (encPair N (encPair N N)) encCostTable

private abbrev T := encCostTable
private abbrev C := encCutChoice
private abbrev Cs := encCutChoices

private theorem minimum_cost_poly : ComputableInPolyTime (fun q : Option Nat × Option Nat => minimumCost q.1 q.2)
    (encPair O O) O := by
  let P := encPair O O
  let s := snd P N
  let Q := encPair P N
  let left := (fst Q N).snd'
  let next := snd Q N
  have both : ComputableInPolyTime (fun q : ((Option Nat × Option Nat) × Nat) × Nat =>
    some (min q.1.2 q.2)) (encPair Q N) O := (optionSome N).comp (binary_min' left next)
  let someFirst := optionElimWithInput (body := fun (q : (Option Nat × Option Nat) × Nat) y => some (min q.2 y))
    (snd' (fst P N)) ((optionSome N).comp s) both
  exact (optionElimWithInput (body := fun (q : Option Nat × Option Nat) x =>
    q.2.elim (some x) fun y => some (min x y)) (fst O O) (snd O O) someFirst).of_enc_eq
    (fun q => by rcases q with ⟨a,b⟩; cases a <;> cases b <;> rfl)

private theorem add_cost_poly : ComputableInPolyTime (fun q : Nat × Option Nat => addCost q.1 q.2)
    (encPair N O) O := by
  let C := encPair N O
  exact optionMapWithInput (f := fun (p : Nat × Option Nat) c => p.1+c) (snd N O)
    (binary_add' (fst C N).fst' (snd C N)) |>.of_enc_eq (fun p => by
      rcases p with ⟨shift,entry⟩
      cases entry <;> rfl)

private theorem update_cost_poly : ComputableInPolyTime (fun p : (CostTable × CutChoice) × Nat =>
    updateCost p.1.1 p.1.2 p.2) (encPair (encPair T C) N) O := by
  let P := encPair T C
  let env := fst P N
  let d := snd P N
  let table := env.fst'
  let row := env.snd'
  let unchanged := listGetD_binary (encA := O) none table d
  let remove := binary_sub' d row.fst'
  let selected := listGetD_binary (encA := O) none table remove
  let first := add_cost_poly.comp (row.snd'.fst'.prod unchanged)
  let second := add_cost_poly.comp (row.snd'.snd'.prod selected)
  let use := (binary_le' row.fst' d).ite second (const none)
  exact (minimum_cost_poly.comp (first.prod use)).of_enc_eq (fun p => by
    simp only [Function.comp_apply,updateCost,selectedCost,tableRead,decide_eq_true_eq])

private theorem initial_costs_poly : ComputableInPolyTime initialCosts U T := by
  have padding : ComputableInPolyTime (fun n => List.replicate n (none : Option Nat)) U T :=
    ((map (const (encIn := U) (encOut := O) none)).comp (unary_range' id')).of_enc_eq
      (fun _ => by simp [List.map_const'])
  exact cons' (const (some 0)) padding

private theorem advance_costs_poly : ComputableInPolyTime (fun p : (Nat × CostTable) × CutChoice =>
    advanceCosts p.1.1 p.1.2 p.2) (encPair (encPair U T) C) T := by
  let P := encPair (encPair U T) C
  let bound := (fst (encPair U T) C).fst'
  let count := unary_add' bound (const 1)
  let cells := TerminalSpines.Native.binary_range_from_unary count
  let env := fst P N
  let args := (env.fst'.snd'.prod env.snd').prod (snd P N)
  exact mapWithInput (f := fun (p : (Nat × CostTable) × CutChoice) d => updateCost p.1.2 p.2 d)
    cells (update_cost_poly.comp args)

theorem cost_limit_poly : ComputableInPolyTime costLimit Cs N := by
  let pair := snd N (encPair N N)
  exact binary_sum.comp (map (binary_max' pair.fst' pair.snd'))

private theorem encoded_table_bound {bound cap : Nat} {xs : List CutChoice} {table : CostTable}
    (exact : ExactCosts bound xs table) (caps : costLimit xs ≤ cap) :
    (T table).length ≤ (bound+1)*(2*((N cap).length+1)+1) := by
  have width : ∀ e ∈ table, (O e).length ≤ (N cap).length+1 := by
    intro e he
    cases e with
    | none => simp
    | some c =>
      obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp he
      obtain ⟨hr,hr'⟩ := List.getElem?_eq_some_iff.mp found
      have row : tableRead table i = some c := (List.getD_eq_getElem _ _ hr).trans hr'
      have value := (choices_bounds (exact.sound i c row)).2.trans caps
      have bits : (N c).length ≤ (N cap).length := by
        rw [length_encNat_eq_size,length_encNat_eq_size]
        exact Nat.size_le_size value
      enc_len
  have fit := length_encList_le O table (b := (N cap).length+1) width
  rwa [exact.length_eq] at fit

theorem build_costs_poly : ComputableInPolyTime (fun q : Nat × List CutChoice => buildCosts q.1 q.2)
    encBoundChoices T := by
  let B := encBoundChoices
  let count := fst U Cs
  let rows := (listReverse C).comp (snd U Cs)
  let orig := cost_limit_poly.comp (snd U Cs)
  let size (q : Nat × List CutChoice) := (q.1+1)*(2*((N (costLimit q.2)).length+1)+1)
  have un : PolyBounded (fun q : Nat × List CutChoice => (B q).length) (fun q => q.1) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using count.polyBounded_length
  have two : PolyBounded (fun q : Nat × List CutChoice => (B q).length) (fun _ => 2) := .const 2
  have poly : PolyBounded (fun q : Nat × List CutChoice => (B q).length) size :=
    (un.add (.const 1)).mul ((two.mul (orig.polyBounded_length.add (.const 1))).add (.const 1))
  have loop := foldlWith_spec count rows (initial_costs_poly.comp count) advance_costs_poly
    (fun q ps table => ExactCosts q.1 ps.reverse table)
    (fun q => initial_costs_exact q.1)
    (fun q ps table item _ valid => by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
        using exact_costs_advance valid item)
    poly (fun q ps table consumed valid => by
      have sub : ps.reverse.Sublist q.2 := by simpa only [Function.comp_apply,List.reverse_reverse] using consumed.sublist.reverse
      have small : costLimit ps.reverse ≤ costLimit q.2 :=
        List.Sublist.sum_le_sum (sub.map _) (fun _ _ => Nat.zero_le _)
      exact encoded_table_bound valid small)
  exact loop.1

theorem has_cheap_split_poly : ComputableInPolyTime
    (fun p : (Nat × (Nat × Nat)) × CostTable => hasCheapSplit p.1.1 p.1.2.1 p.1.2.2 p.2) encSplitCheck encBool := by
  let E := encSplitCheck
  let row := encPair O U
  let S := encPair E row
  let outer := fst S N
  let info := outer.fst'.fst'
  let total := info.fst'
  let offset := info.snd'.fst'
  let baseCost := info.snd'.snd'
  let index := unary_to_binary.comp outer.snd'.snd'
  let mass := binary_add' offset index
  let smaller := binary_min' mass (binary_sub' total mass)
  let price := binary_add' baseCost (snd S N)
  let check := binary_lt' price smaller
  let verdict := optionElimWithInput (body := fun (x : ((Nat × (Nat × Nat)) × CostTable) × (Option Nat × Nat)) c =>
    decide (x.1.1.2.2+c < min (x.1.1.2.1+x.2.2) (x.1.1.1-(x.1.1.2.1+x.2.2))))
    (snd E row).fst' (const false) check
  refine (anyWithInput (test := fun (p : (Nat × (Nat × Nat)) × CostTable) (r : Option Nat × Nat) =>
      r.1.elim false (fun c => decide (p.1.2.2+c < min (p.1.2.1+r.2) (p.1.1-(p.1.2.1+r.2)))))
      ((zipIdx O).comp (snd (encPair N (encPair N N)) T)) verdict).of_enc_eq (fun p => ?_)
  apply congrArg encBool
  unfold hasCheapSplit
  congr 1
  funext r
  cases r.1 <;> rfl

#print axioms build_costs_poly
#print axioms has_cheap_split_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
