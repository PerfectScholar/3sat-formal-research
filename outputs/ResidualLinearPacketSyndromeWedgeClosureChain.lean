import ResidualLinearPacketSyndromeWedgeClosure

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback.Chain

open Contraction (Table)
open Fundamental.Blocks.Wiring (linkedCheck linkedCheck_exact)

set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

def phase (i : Nat) : Bool := decide (i % 2 = 1)
def pin (i : Nat) : Edge × Bool := ((0,i+2),phase i)
def wedge (i : Nat) : Wedge := (i % 2,i+2,i+3)
def pins (k : Nat) : Board := ((0,1),true) :: (List.range (k+1)).map pin
def stage (k n : Nat) : Query := (pins k,(List.range' k n).map wedge)

private def paint (v : Nat) : Bool := if v = 1 then true else phase (v-2)

private theorem paint_zero : paint 0 = false := rfl
private theorem paint_one : paint 1 = true := rfl

private theorem paint_fresh (i : Nat) : paint (i+2) = phase i := by
  have ne : i+2 ≠ 1 := by omega
  simp [paint,ne]

private theorem paint_anchor (i : Nat) : paint (i % 2) = phase i := by
  by_cases odd : i % 2 = 1
  · simp [odd,phase,paint_one]
  · have even : i % 2 = 0 := by omega
    simp [even,phase,paint_zero]

private theorem next_phase (i : Nat) : phase (i+1) = !phase i := by
  by_cases odd : i % 2 = 1
  · have even : (i+1) % 2 = 0 := by omega
    simp [phase,odd,even]
  · have next : (i+1) % 2 = 1 := by omega
    simp [phase,odd,next]

private theorem paint_pins (k : Nat) : (Contraction.equations (pins k)).Holds paint := by
  apply (Contraction.pins_hold _ _).mpr
  intro e he
  rcases List.mem_cons.mp he with rfl | used
  · rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    simp [pin,edgeBit,paint_zero,paint_fresh]

private theorem small_link (k : Nat) {v : Nat} (small : v ≤ k+2) :
    Linked (Contraction.graph (pins k)) v 0 := by
  rcases v with _ | v
  · exact Relation.EqvGen.refl 0
  rcases v with _ | v
  · apply Relation.EqvGen.symm
    apply Relation.EqvGen.rel
    exact List.mem_map_of_mem (f := Prod.fst) (List.mem_cons_self :
      ((0,1),true) ∈ pins k)
  · have hi : v ∈ List.range (k+1) := List.mem_range.mpr (by omega)
    have he : pin v ∈ pins k := List.mem_cons_of_mem _ (List.mem_map_of_mem hi)
    apply Relation.EqvGen.symm
    apply Relation.EqvGen.rel
    exact List.mem_map_of_mem (f := Prod.fst) he

private theorem graph_bounded (k : Nat) {e : Edge} (used : e ∈ Contraction.graph (pins k)) :
    e.1 ≤ k+2 ∧ e.2 ≤ k+2 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  rcases List.mem_cons.mp hp with rfl | tail
  · simp
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp tail
    have bound := List.mem_range.mp hi
    simp only [pin, Nat.zero_le,true_and]
    omega

private theorem large_isolated {k v u : Nat} (large : k+2 < v)
    (connected : Linked (Contraction.graph (pins k)) v u) : u = v := by
  have compare {x y : Nat} (path : Linked (Contraction.graph (pins k)) x y) :
      x = v ↔ y = v := by
    induction path with
    | rel x y used =>
      have bound := graph_bounded k used
      constructor <;> intro eq <;> omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact (compare connected).mp rfl

private theorem read_stage (k n : Nat) {v : Nat} (used : v ∈ names (stage k n)) :
    Contraction.lookup (Contraction.table (names (stage k n)) (pins k)) v =
      if v ≤ k+2 then (0,paint v) else (v,false) := by
  let ns := names (stage k n)
  rw [Contraction.table_read used]
  change Contraction.data ns (pins k) v = _
  by_cases small : v ≤ k+2
  · have connected := small_link k small
    have first : ∃ tail, ns = 0 :: tail := ⟨_,rfl⟩
    obtain ⟨tail,decl⟩ := first
    have yes : linkedCheck (Contraction.graph (pins k)) (v,0) = true :=
      (linkedCheck_exact _ _).mpr connected
    have root : Contraction.rep ns (Contraction.graph (pins k)) v = 0 := by
      simp only [Contraction.rep,Contraction.candidates,decl,List.filter_cons,yes,ite_true,List.headD_cons]
    have bias := Contraction.bias_exact (paint_pins k) connected
    simp only [Contraction.data,ite_eq_left small,root,bias,edgeBit,paint_zero,Bool.xor_false]
  · have large : k+2 < v := by omega
    have root : Contraction.rep ns (Contraction.graph (pins k)) v = v :=
      large_isolated large (Contraction.rep_linked ns (Contraction.graph (pins k)) v)
    have identity : Linked (Contraction.graph (pins k)) v v := Relation.EqvGen.refl _
    have bias := Contraction.bias_exact (paint_pins k) identity
    simp only [Contraction.data,ite_eq_right small,root,bias,edgeBit,Bool.xor_self]

private theorem wedge_in_stage {k n i : Nat} (hi : i ∈ List.range' k n)
    {v : Nat} (used : v ∈ wedgeNames (wedge i)) : v ∈ names (stage k n) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨wedge i,List.mem_map_of_mem hi,used⟩)

private theorem read_wedge (k n i : Nat) (hi : i ∈ List.range' k n) :
    signature (Contraction.table (names (stage k n)) (pins k)) (wedge i) =
      ((0,phase i),
        if i+2 ≤ k+2 then (0,phase i) else (i+2,false),
        if i+3 ≤ k+2 then (0,phase (i+1)) else (i+3,false)) := by
  have root := read_stage k n (wedge_in_stage hi (v := i%2) (by simp [wedgeNames,wedge]))
  have first := read_stage k n (wedge_in_stage hi (v := i+2) (by simp [wedgeNames,wedge]))
  have second := read_stage k n (wedge_in_stage hi (v := i+3) (by simp [wedgeNames,wedge]))
  have early : i%2 ≤ k+2 := by omega
  simp only [signature,wedge,root,first,second,ite_eq_left early,paint_anchor,paint_fresh]

private theorem head_collapses (k n : Nat) :
    collapse (signature (Contraction.table (names (stage k (n+1))) (pins k)) (wedge k))
      = some [pin (k+1)] := by
  have hk : k ∈ List.range' k (n+1) := List.mem_cons_self
  have late : ¬ k+3 ≤ k+2 := by omega
  rw [read_wedge k (n+1) k hk]
  simp only [Nat.le_refl,ite_true,ite_eq_right late,collapse,beq_self_eq_true,Bool.xor_self,
    Bool.false_eq_true,ite_false,need,Bool.xor_false,pin,next_phase,Bool.true_xor,Nat.add_assoc]

private theorem tail_open (k n : Nat) {i : Nat} (hi : i ∈ List.range' (k+1) n) :
    collapse (signature (Contraction.table (names (stage k (n+1))) (pins k)) (wedge i)) = none := by
  have seen : i ∈ List.range' k (n+1) := List.mem_cons_of_mem _ hi
  have lower : k+1 ≤ i := (List.mem_range'_1.mp hi).1
  have left : ¬ i+2 ≤ k+2 := by omega
  have right : ¬ i+3 ≤ k+2 := by omega
  rw [read_wedge k (n+1) i seen,ite_eq_right left,ite_eq_right right]
  simp [collapse]

private theorem all_open (ws : List Wedge) :
    gather (ws.map (fun w => (w,none))) = [] ∧ keep (ws.map (fun w => (w,none))) = ws := by
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    refine ⟨?_,?_⟩
    · change gather (ws.map (fun v => (v,none))) = []
      exact ih.1
    · change w :: keep (ws.map (fun v => (v,none))) = w :: ws
      exact congrArg (List.cons w) ih.2

theorem stage_step (k n : Nat) : step (stage k (n+1)) = stage (k+1) n := by
  let q := stage k (n+1)
  let ws := (List.range' (k+1) n).map wedge
  let ps := Contraction.table (names q) q.1
  have all : ws.map (fun w => (w,collapse (signature ps w))) =
      ws.map (fun w => (w,none)) := by
    apply List.map_congr_left
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact congrArg (Prod.mk (wedge i)) (tail_open k n hi)
  have marks : inspect q = (wedge k,some [pin (k+1)]) :: ws.map (fun w => (w,none)) := by
    have rows : q.2 = wedge k :: ws := rfl
    have hit : collapse (signature ps (wedge k)) = some [pin (k+1)] := head_collapses k n
    change q.2.map (fun w => (w,collapse (signature ps w))) = _
    rw [rows,List.map_cons,hit,all]
  have nextPins : pins (k+1) = pins k ++ [pin (k+1)] := by
    simp only [pins,List.range_succ (n := k+1),List.map_append,List.map_cons,List.map_nil,List.cons_append]
  change step q = _
  have tails := all_open ws
  apply Prod.ext
  · simp only [step,marks,gather,List.flatMap_cons,Option.getD_some]
    change pins k ++ ([pin (k+1)] ++ gather (ws.map fun w => (w,none))) = pins (k+1)
    rw [tails.1,List.append_nil,← nextPins]
  · change keep (inspect q) = ws
    rw [marks]
    simpa only [keep,List.filter_cons,Option.isNone_some,Bool.false_eq_true,ite_false] using tails.2

theorem stage_after (k n : Nat) : (step^[k]) (stage 0 (k+n)) = stage k n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have count : k+1+n = k+(n+1) := by omega
    rw [Function.iterate_succ_apply',count,ih (n+1),stage_step]

theorem sharp_round_bound (n k : Nat) (before : k < n) :
    step ((step^[k]) (stage 0 n)) ≠ (step^[k]) (stage 0 n) := by
  have splits : n = k+((n-k-1)+1) := by omega
  rw [splits,stage_after,stage_step]
  intro same
  have lengths := congrArg (fun q : Query => q.2.length) same
  simp only [stage,List.length_map,List.length_range'] at lengths
  omega

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.Feedback.Chain
