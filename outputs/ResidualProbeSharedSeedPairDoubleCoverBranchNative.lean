import ResidualProbeSharedSeedPairDoubleCoverBranchSurplus

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Pivot (drop neighbors)
open Tie.FixedPoint (within)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev D := encPair Es Ns
private abbrev Q := encPair Es N

theorem relaxation_poly : ComputableInPolyTime relaxation Es U := by
  have run := optionElimWithInput (body := fun (_ : Edges) cost => cost)
    (pair_minimum_poly.comp lifted_poly) (const 0) (snd Es U)
  exact run.of_enc_eq (fun g => by
    cases result : pairMinimum (lifted g) <;> simp [relaxation,result])

theorem paid_relaxation_poly : ComputableInPolyTime (fun p : Edges × List Nat => paidRelaxation p.1 p.2) D U := by
  let size := (length_list N).comp (snd Es Ns)
  let after := relaxation_poly.comp Components.drop_poly
  exact (unary_add' (unary_add' size size) after).of_enc_eq (fun p => by simp [paidRelaxation,two_mul])

private theorem omission_tests_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × Nat => (p.1.1.contains (p.2,p.2),
      decide ((vertices p.1.1).length+p.1.2 ≤ paidRelaxation p.1.1 (neighbors p.1.1 p.2))))
    (encPair Q N) (encPair B B) := by
  let input := fst Q N
  let g := input.fst'
  let v := snd Q N
  let hasLoop := contains g (v.prod v)
  let paid := Components.neighbors_poly.comp (g.prod v)
  let after := unary_to_binary.comp (paid_relaxation_poly.comp (g.prod paid))
  let vertexCount := unary_to_binary.comp ((length_list N).comp (vertices_poly.comp g))
  let target := binary_add' vertexCount input.snd'
  exact hasLoop.prod (binary_le' target after)

theorem margin_check_poly : ComputableInPolyTime (fun p : Edges × Nat => marginCheck p.1 p.2) Q B :=
  allWithInput (test := fun (p : Edges × Nat) v => p.1.contains (v,v) ||
    decide ((vertices p.1).length+p.2 ≤ paidRelaxation p.1 (neighbors p.1 v)))
    (vertices_poly.comp (fst Es N)) ((bool_or' (fst B B) (snd B B)).comp omission_tests_poly)

def choosePivot (g : Edges) (s : Nat) : Option Nat :=
  (vertices g).find? fun v => !g.contains (v,v) &&
    decide ((vertices g).length+s ≤ paidRelaxation g (neighbors g v))

theorem chosen_pivot {g : Edges} {s v : Nat} (found : choosePivot g s = some v) :
    v ∈ vertices g ∧ (v,v) ∉ g ∧ (vertices g).length+s ≤ paidRelaxation g (neighbors g v) := by
  have passed := List.find?_some found
  refine ⟨List.mem_of_find?_eq_some found,?_⟩
  simpa [Bool.and_eq_true,Bool.eq_false_iff] using passed

theorem chosen_omission_decreases {g : Edges} {k s v : Nat} (fixed : Tie.pick g = none)
    (found : choosePivot g s = some v) (pay : (neighbors g v).length ≤ k)
    (viable : relaxation (drop g (neighbors g v)) ≤ 2*(k-(neighbors g v).length)) :
    slack (drop g (neighbors g v),k-(neighbors g v).length)+s ≤ slack (g,k) := by
  apply viable_branch_slack pay viable
  rw [relaxation_at_fixed fixed]
  exact (chosen_pivot found).2.2

theorem choose_pivot_poly : ComputableInPolyTime (fun p : Edges × Nat => choosePivot p.1 p.2)
    Q (encOption N) :=
  findWithInput (test := fun (p : Edges × Nat) v => !p.1.contains (v,v) &&
    decide ((vertices p.1).length+p.2 ≤ paidRelaxation p.1 (neighbors p.1 v)))
    (vertices_poly.comp (fst Es N))
    ((bool_and' (bool_not.comp (fst B B)) (snd B B)).comp omission_tests_poly)

theorem force_budget {g : Edges} {pins : List Nat} {k : Nat} (unique : pins.Nodup)
    (active : pins ⊆ vertices g) :
    (∃ t : Finset Nat, edgeCover g t ∧ pins.toFinset ⊆ t ∧ t.card ≤ k) ↔
      pins.length ≤ k ∧ Tie.FixedPoint.within (drop g pins,k-pins.length) := by
  obtain ⟨n,best⟩ := Pendant.exact_exists (drop g pins)
  obtain ⟨⟨w,_,selected,cover,count⟩,lower⟩ := Pivot.force_exact unique active best
  rw [Pendant.within_cost best]
  constructor
  · rintro ⟨t,hit,paid,bound⟩
    have enough := (lower t hit paid).trans bound
    omega
  · rintro ⟨enough,rest⟩
    exact ⟨w,cover,selected,by omega⟩

theorem include_or_omit {g : Edges} {k v : Nat} (live : v ∈ vertices g) :
    Tie.FixedPoint.within (g,k) ↔
      (1 ≤ k ∧ Tie.FixedPoint.within (drop g [v],k-1)) ∨
      ((v,v) ∉ g ∧ (neighbors g v).length ≤ k ∧
        Tie.FixedPoint.within (drop g (neighbors g v),k-(neighbors g v).length)) := by
  have take := force_budget (g := g) (pins := [v]) (k := k) (by simp) (by simpa using live)
  have skip := force_budget (g := g) (pins := neighbors g v) (k := k)
    (Pivot.neighbors_nodup g v) (neighbors_active g v)
  constructor
  · rintro ⟨t,cover,count⟩
    by_cases selected : v ∈ t
    · exact .inl (take.mp ⟨t,cover,by simpa using selected,count⟩)
    · have noLoop : (v,v) ∉ g := fun edge => (cover (v,v) edge).elim selected selected
      have paid : (neighbors g v).toFinset ⊆ t := by
        intro w used
        exact (Pivot.neighbors_iff.mp (List.mem_toFinset.mp used)).elim
          (fun edge => (cover (v,w) edge).resolve_left selected)
          (fun edge => (cover (w,v) edge).resolve_right selected)
      exact .inr ⟨noLoop,skip.mp ⟨t,cover,paid,count⟩⟩
  · rintro (chosen | ⟨_,omitted⟩)
    · obtain ⟨t,hit,_,cap⟩ := take.mpr chosen
      exact ⟨t,hit,cap⟩
    · obtain ⟨t,hit,_,cap⟩ := skip.mpr omitted
      exact ⟨t,hit,cap⟩

theorem relaxation_prunes {g : Edges} {k : Nat} (over : 2*k < relaxation g) :
    ¬Tie.FixedPoint.within (g,k) := by
  rintro ⟨t,cover,budget⟩
  have all : edgeCover (lifted g) (packed t t) :=
    packed_cover.mpr fun e he => ⟨cover e he,(cover e he).symm⟩
  have lower := (relaxation_exact g).2 _ all
  rw [packed_card] at lower
  omega

theorem viable_branches_complete {g : Edges} {k v : Nat} (live : v ∈ vertices g) :
    Tie.FixedPoint.within (g,k) ↔
      (1 ≤ k ∧ relaxation (drop g [v]) ≤ 2*(k-1) ∧ Tie.FixedPoint.within (drop g [v],k-1)) ∨
      ((v,v) ∉ g ∧ (neighbors g v).length ≤ k ∧
        relaxation (drop g (neighbors g v)) ≤ 2*(k-(neighbors g v).length) ∧
        Tie.FixedPoint.within (drop g (neighbors g v),k-(neighbors g v).length)) := by
  rw [include_or_omit live]
  constructor
  · rintro (⟨pay,hit⟩ | ⟨noLoop,pay,hit⟩)
    · exact .inl ⟨pay,Nat.le_of_not_gt (fun bad => relaxation_prunes bad hit),hit⟩
    · exact .inr ⟨noLoop,pay,Nat.le_of_not_gt (fun bad => relaxation_prunes bad hit),hit⟩
  · rintro (⟨pay,_,hit⟩ | ⟨noLoop,pay,_,hit⟩)
    · exact .inl ⟨pay,hit⟩
    · exact .inr ⟨noLoop,pay,hit⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch
