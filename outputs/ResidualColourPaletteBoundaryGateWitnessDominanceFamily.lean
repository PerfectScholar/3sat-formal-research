import ResidualColourPaletteBoundaryGateWitnessDominanceSolver
import ResidualColourPaletteBoundaryGateWitnessExchangeFamily

/-! Retain the synchronized cycle and give each second alternative one
additional conflict. The alternatives are comparable but no longer equal. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Family

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build conflict_exact)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1700000

def penalties (n : Nat) : List (Nat × Nat) :=
  (List.range (n+3)).map (fun i => (Exchange.Family.alternate i true,Exchange.Family.baseline i))

def extraEdges (n : Nat) : List (Nat × Nat) := Exchange.Family.edges n ++ penalties n

def board (n : Nat) : CNF Nat := (extraEdges n).map Exchange.Family.forbid

def source (n : Nat) : CNF Nat := board n ++ Exchange.Family.demands n

def data (n : Nat) := Exchange.Quotient.census (build (board n),Exchange.Family.demands n)

private theorem edge_board_binary (graph : List (Nat × Nat)) : Binary (graph.map Exchange.Family.forbid) := by
  intro r hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

private theorem forbid_off {a : Nat → Bool} {p q : Nat}
    (checked : (Exchange.Family.forbid (p,q)).eval a = true) (left : a p = true) : a q = false := by
  simpa [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,left] using checked

private theorem edge_conflict {graph : List (Nat × Nat)} (noLoop : ∀ e ∈ graph,e.1 ≠ e.2) (x y : Nat) :
    conflict (build (graph.map Exchange.Family.forbid),(x,true),(y,true)) = true ↔ (x,y) ∈ graph ∨ (y,x) ∈ graph := by
  constructor
  · intro clash
    by_contra missing
    let a (v : Nat) : Bool := (v == x) || (v == y)
    have base : (CNF.eval a (graph.map Exchange.Family.forbid)) = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨⟨p,q⟩,edge,rfl⟩ := List.mem_map.mp hr
      by_cases ph : a p = true
      · have qh : a q = false := by
          apply Bool.eq_false_iff.mpr
          intro qOn
          have pxy : p = x ∨ p = y := by simpa [a] using ph
          have qxy : q = x ∨ q = y := by simpa [a] using qOn
          have apart := noLoop _ edge
          rcases pxy with rfl | rfl <;> rcases qxy with rfl | rfl
          · exact apart rfl
          · exact missing (.inl edge)
          · exact missing (.inr edge)
          · exact apart rfl
        simp [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,ph,qh]
      · simp [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,Bool.eq_false_iff.mpr ph]
    have live : BinaryClauseMinimum.Model (graph.map Exchange.Family.forbid) [(x,true),(y,true)] := ⟨a,base,by
      intro l hl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> simp [a]⟩
    exact Bool.false_ne_true (((pair_compatible (edge_board_binary graph) _ _).mpr live).symm.trans clash)
  · intro edge
    by_contra missed
    have pairOk := Bool.eq_false_iff.mpr missed
    obtain ⟨a,base,pinned⟩ := (pair_compatible (edge_board_binary graph) _ _).mp pairOk
    have xOn : a x = true := pinned _ List.mem_cons_self
    have yOn : a y = true := pinned _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases edge with left | right
    · have checked := (CNF.eval_eq_true_iff ..).mp base _ (List.mem_map_of_mem (f := Exchange.Family.forbid) left)
      exact Bool.false_ne_true ((forbid_off checked xOn).symm.trans yOn)
    · have checked := (CNF.eval_eq_true_iff ..).mp base _ (List.mem_map_of_mem (f := Exchange.Family.forbid) right)
      exact Bool.false_ne_true ((forbid_off checked yOn).symm.trans xOn)

private theorem alternate_ne_base (i j : Nat) (b : Bool) : Exchange.Family.alternate i b ≠ Exchange.Family.baseline j := by
  cases b <;> simp [Exchange.Family.alternate,Exchange.Family.baseline] <;> omega

private theorem a_ne_c (i j : Nat) : Exchange.Family.alternate i false ≠ Exchange.Family.alternate j true := by
  simp [Exchange.Family.alternate]
  omega

private theorem old_no_loop (n : Nat) : ∀ e ∈ Exchange.Family.edges n,e.1 ≠ e.2 := by
  intro e used
  rcases List.mem_cons.mp used with rfl | others
  · simp [Exchange.Family.baseline]
  · obtain ⟨⟨i,j⟩,_,part⟩ := List.mem_flatMap.mp others
    rcases List.mem_cons.mp part with rfl | second
    · exact alternate_ne_base i j false
    · obtain rfl := List.mem_singleton.mp second
      exact alternate_ne_base i j true

private theorem extended_no_loop (n : Nat) : ∀ e ∈ extraEdges n,e.1 ≠ e.2 := by
  intro e used
  rcases List.mem_append.mp used with old | new
  · exact old_no_loop n e old
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp new
    exact alternate_ne_base i i true

private theorem penalty_avoids_a {n i z : Nat} :
    (Exchange.Family.alternate i false,z) ∉ penalties n ∧ (z,Exchange.Family.alternate i false) ∉ penalties n := by
  constructor
  · intro used
    obtain ⟨j,_,eq⟩ := List.mem_map.mp used
    exact a_ne_c i j (congrArg Prod.fst eq).symm
  · intro used
    obtain ⟨j,_,eq⟩ := List.mem_map.mp used
    exact alternate_ne_base i j false (congrArg Prod.snd eq).symm

private theorem links_no_loop {i n : Nat} : (i,i) ∉ Exchange.Family.links n := by
  intro used
  rcases List.mem_append.mp used with forward | last
  · obtain ⟨j,_,eq⟩ := List.mem_map.mp forward
    have h := congrArg Prod.fst eq
    have k := congrArg Prod.snd eq
    dsimp at h k
    omega
  · have eq := List.mem_singleton.mp last
    have h := congrArg Prod.fst eq
    have k := congrArg Prod.snd eq
    dsimp at h k
    omega

private theorem old_alt_same_row {n i : Nat} :
    (Exchange.Family.alternate i false,Exchange.Family.baseline i) ∉ Exchange.Family.edges n := by
  intro used
  rcases List.mem_cons.mp used with head | tail
  · exact alternate_ne_base i 0 false (congrArg Prod.fst head)
  · obtain ⟨⟨j,k⟩,link,found⟩ := List.mem_flatMap.mp tail
    rcases List.mem_cons.mp found with first | second
    · have alt := congrArg Prod.fst first
      have old := congrArg Prod.snd first
      have jEq : j = i := by dsimp [Exchange.Family.alternate] at alt; omega
      have kEq : k = i := by dsimp [Exchange.Family.baseline] at old; omega
      exact links_no_loop (jEq ▸ kEq ▸ link)
    · exact a_ne_c i j (congrArg Prod.fst (List.mem_singleton.mp second))

private theorem ends_at_baseline {n : Nat} {x y : Nat} (p : (x,y) ∈ extraEdges n) :
    ∃ i,y = Exchange.Family.baseline i := by
  rcases List.mem_append.mp p with before | after
  · rcases List.mem_cons.mp before with first | later
    · exact ⟨n+2,congrArg Prod.snd first⟩
    · obtain ⟨⟨i,j⟩,_,found⟩ := List.mem_flatMap.mp later
      rcases List.mem_cons.mp found with done | last
      · exact ⟨j,congrArg Prod.snd done⟩
      · exact ⟨j,congrArg Prod.snd (List.mem_singleton.mp last)⟩
  · obtain ⟨i,_,found⟩ := List.mem_map.mp after
    exact ⟨i,(congrArg Prod.snd found).symm⟩

private theorem alphabet_has {n i : Nat} (hi : i < n+3) {l : Lit} (inside : l ∈ Exchange.Family.choice i) :
    l ∈ (data n).2.2 :=
  List.mem_dedup.mpr (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.mem_range.mpr hi),inside⟩)

private theorem choice_alt (i : Nat) (bit : Bool) : (Exchange.Family.alternate i bit,true) ∈ Exchange.Family.choice i := by
  cases bit <;> simp [Exchange.Family.choice]

private theorem choice_base (i : Nat) : (Exchange.Family.baseline i,true) ∈ Exchange.Family.choice i := by simp [Exchange.Family.choice]

theorem alternate_dominates (n i : Nat) :
    Replaces (data n) (Exchange.Family.alternate i false,true) (Exchange.Family.alternate i true,true) := by
  have prior := Exchange.Quotient.signature_exact.mp (Exchange.Family.alternatives_same_profile n i)
  constructor
  · intro r hr old
    exact List.contains_iff_mem.mp ((prior.1 r hr).trans (List.contains_iff_mem.mpr old))
  · intro t ht available
    apply Bool.eq_false_iff.mpr
    intro clash
    have h : t ∈ (Exchange.Family.demands n).flatten := List.mem_dedup.mp ht
    obtain ⟨r,hr,inside⟩ := List.mem_flatten.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    have signed : t.2 = true := by
      simp only [Exchange.Family.choice,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl <;> rfl
    obtain ⟨name,sgn⟩ := t
    change sgn = true at signed
    subst sgn
    have edge := (edge_conflict (extended_no_loop n) (Exchange.Family.alternate i false) name).mp clash
    have oldEdge : (Exchange.Family.alternate i false,name) ∈ Exchange.Family.edges n ∨ (name,Exchange.Family.alternate i false) ∈ Exchange.Family.edges n := by
      rcases edge with left | right
      · exact .inl ((List.mem_append.mp left).resolve_right penalty_avoids_a.1)
      · exact .inr ((List.mem_append.mp right).resolve_right penalty_avoids_a.2)
    have oldClash := (edge_conflict (old_no_loop n) _ _).mpr oldEdge
    have oldC := (prior.2 (name,true) ht).symm.trans oldClash
    have addEdge := (edge_conflict (old_no_loop n) _ _).mp oldC
    have newClash := (edge_conflict (extended_no_loop n) _ _).mpr
      (addEdge.imp (List.mem_append_left _) (List.mem_append_left _))
    exact Bool.false_ne_true (available.symm.trans newClash)

private theorem penalty_conflict {n i : Nat} (hi : i < n+3) :
    conflict (build (board n),(Exchange.Family.alternate i true,true),(Exchange.Family.baseline i,true)) = true :=
  (edge_conflict (extended_no_loop n) _ _).mpr (.inl
    (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))))

private theorem first_same_row_clear (n i : Nat) :
    conflict (build (board n),(Exchange.Family.alternate i false,true),(Exchange.Family.baseline i,true)) = false := by
  apply Bool.eq_false_iff.mpr
  intro clash
  rcases (edge_conflict (extended_no_loop n) _ _).mp clash with left | right
  · rcases List.mem_append.mp left with old | new
    · exact old_alt_same_row old
    · exact penalty_avoids_a.1 new
  · obtain ⟨j,eq⟩ := ends_at_baseline right
    exact alternate_ne_base i j false eq

theorem alternate_strict {n i : Nat} (hi : i < n+3) :
    ¬ Replaces (data n) (Exchange.Family.alternate i true,true) (Exchange.Family.alternate i false,true) := by
  intro opposite
  have alpha := alphabet_has hi (choice_base i)
  exact Bool.false_ne_true ((opposite.2 (Exchange.Family.baseline i,true) alpha (first_same_row_clear n i)).symm.trans
    (penalty_conflict hi))

theorem inferior_removed {n i : Nat} (hi : i < n+3) :
    (Exchange.Family.alternate i true,true) ∉ kept (data n) :=
  strict_removes (alphabet_has hi (choice_alt i false)) (alternate_dominates n i) (alternate_strict hi)

theorem modified_satisfiable (n : Nat) : (source n).Satisfiable := by
  obtain ⟨a,valid⟩ := Exchange.Family.family_satisfiable n
  obtain ⟨base,hs⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans valid)
  have additions : CNF.eval a ((penalties n).map Exchange.Family.forbid) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨p,edge,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,range,rfl⟩ := List.mem_map.mp edge
    have off := Exchange.Family.every_choice_changes valid i (List.mem_range.mp range)
    simp [Exchange.Family.forbid,Clause.eval_cons,Literal.eval,off]
  exact ⟨a,by simpa [source,board,extraEdges,List.map_append,CNF.eval_append,base,additions,hs]⟩

theorem modified_change_distance {n : Nat} {a : Nat → Bool} (valid : (source n).eval a = true) :
    Exchange.Family.changed n a = n+3 := by
  have partsAll : CNF.eval a ((Exchange.Family.edges n).map Exchange.Family.forbid) = true ∧
      CNF.eval a ((penalties n).map Exchange.Family.forbid) = true ∧ (Exchange.Family.demands n).eval a = true := by
    simpa [source,board,extraEdges,List.map_append,CNF.eval_append,Bool.and_eq_true,and_assoc] using valid
  have parts := And.intro partsAll.1 partsAll.2.2
  have was : (Exchange.Family.source n).eval a = true := by
    simpa [Exchange.Family.source,Exchange.Family.board,CNF.eval_append,Bool.and_eq_true] using parts
  exact Exchange.Family.change_distance was

theorem family_binary_dominance (n : Nat) :
    ∀ r ∈ project (build (board n),Exchange.Family.demands n),r.length ≤ 2 := by
  apply project_binary_of_two
  intro r used
  obtain ⟨i,range,rfl⟩ := List.mem_map.mp used
  have hi := List.mem_range.mp range
  refine ⟨(Exchange.Family.alternate i false,true),alphabet_has hi (choice_alt i false),
    (Exchange.Family.baseline i,true),alphabet_has hi (choice_base i),?_⟩
  intro l hl
  have self (x : Lit) : Replaces (data n) x x := ⟨fun _ _ h => h,fun _ _ h => h⟩
  simp only [Exchange.Family.choice,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact .inl (self _)
  · exact .inl (alternate_dominates _ _)
  · exact .inr (self _)

theorem family_binary_answer (n : Nat) :
    Exchange.binaryAnswer (board n,project (build (board n),Exchange.Family.demands n)) = some true := by
  have ready := (binaryAnswer_available (board n) _).mpr (family_binary_dominance n)
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp ready
  have yes := (Exchange.binaryAnswer_exact (edge_board_binary _) found).mpr
    ((project_exact (edge_board_binary _)).mpr (modified_satisfiable n))
  rwa [yes] at found

private theorem baseline_profile_distinct (n : Nat) (bit : Bool) :
    Exchange.Quotient.signature (data n,(Exchange.Family.baseline 0,true)) ≠
      Exchange.Quotient.signature (data n,(Exchange.Family.alternate 0 bit,true)) := by
  intro same
  let last := Exchange.Family.alternate (n+2) false
  have alpha := alphabet_has (n := n) (show n+2 < n+3 by omega) (choice_alt (n+2) false)
  have backward : (n+2,0) ∈ Exchange.Family.links n := List.mem_append_right _ List.mem_cons_self
  have old : (last,Exchange.Family.baseline 0) ∈ Exchange.Family.edges n := by
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨(n+2,0),backward,List.mem_cons_self⟩
  have blocked : conflict (build (board n),(Exchange.Family.baseline 0,true),(last,true)) = true :=
    (edge_conflict (extended_no_loop n) _ _).mpr (.inr (List.mem_append_left _ old))
  have clear : conflict (build (board n),(Exchange.Family.alternate 0 bit,true),(last,true)) = false := by
    apply Bool.eq_false_iff.mpr
    intro clash
    rcases (edge_conflict (extended_no_loop n) _ _).mp clash with left | right
    · obtain ⟨j,eq⟩ := ends_at_baseline left
      exact alternate_ne_base (n+2) j false eq
    · obtain ⟨j,eq⟩ := ends_at_baseline right
      exact alternate_ne_base 0 j bit eq
  exact Bool.false_ne_true (clear.symm.trans
    (((Exchange.Quotient.signature_exact.mp same).2 _ alpha).symm.trans blocked))

private theorem alternate_profiles_distinct (n : Nat) :
    Exchange.Quotient.signature (data n,(Exchange.Family.alternate 0 false,true)) ≠
      Exchange.Quotient.signature (data n,(Exchange.Family.alternate 0 true,true)) := by
  intro same
  apply alternate_strict (show 0 < n+3 by omega)
  apply profile_exact.mp
  have keys : profile (data n,(Exchange.Family.alternate 0 false,true)) =
      profile (data n,(Exchange.Family.alternate 0 true,true)) := congrArg features same
  rw [keys]

theorem equality_first_row_length (n : Nat) :
    (Exchange.Quotient.projectRow
      (Exchange.Quotient.representatives (data n),Exchange.Family.choice 0)).length = 3 := by
  let q := data n
  let r := Exchange.Family.choice 0
  let short := Exchange.Quotient.projectRow (Exchange.Quotient.representatives q,r)
  have inSeed : r ∈ Exchange.Family.demands n :=
    List.mem_map_of_mem (List.mem_range.mpr (by omega))
  have profilesInjective {x y : Lit} (hx : x ∈ r) (hy : y ∈ r)
      (same : Exchange.Quotient.signature (q,x) = Exchange.Quotient.signature (q,y)) : x = y := by
    simp only [r,Exchange.Family.choice,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact (alternate_profiles_distinct n same).elim
      | exact (alternate_profiles_distinct n same.symm).elim
      | exact (baseline_profile_distinct n false same).elim
      | exact (baseline_profile_distinct n false same.symm).elim
      | exact (baseline_profile_distinct n true same).elim
      | exact (baseline_profile_distinct n true same.symm).elim
  have containsAll : r ⊆ short := by
    intro l used
    obtain ⟨x,chosen,same⟩ := Exchange.Quotient.representative_exists
      (q := q) (alphabet_has (show 0 < n+3 by omega) used)
    have inRow : x ∈ r := List.contains_iff_mem.mp
      (((Exchange.Quotient.signature_exact.mp same).1 r inSeed).symm.trans (List.contains_iff_mem.mpr used))
    have sameLiteral := profilesInjective used inRow same
    exact Exchange.Quotient.projectRow_exact.mpr ⟨used,sameLiteral.symm ▸ chosen⟩
  have lower : 3 ≤ short.length := (by decide : r.Nodup).length_le_of_subset containsAll
  have upper : short.length ≤ 3 := Exchange.Quotient.project_width
    (p := (build (board n),Exchange.Family.demands n))
    (fun r hr => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr; exact le_rfl)
    short (List.mem_map_of_mem inSeed)
  exact Nat.le_antisymm upper lower

theorem equality_family_declines (n : Nat) :
    Exchange.binaryAnswer (board n,Exchange.Quotient.project (build (board n),Exchange.Family.demands n)) = none := by
  let p := (build (board n),Exchange.Family.demands n)
  cases found : Exchange.binaryAnswer (board n,Exchange.Quotient.project p) with
  | none => rfl
  | some b =>
    have available : (Exchange.binaryAnswer (board n,Exchange.Quotient.project p)).isSome = true := by
      rw [found]
      rfl
    have input : Exchange.Family.choice 0 ∈ Exchange.Family.demands n :=
      List.mem_map_of_mem (List.mem_range.mpr (by omega))
    have width := (binaryAnswer_available _ _).mp available
      (Exchange.Quotient.projectRow (Exchange.Quotient.representatives (data n),Exchange.Family.choice 0))
      (List.mem_map_of_mem input)
    rw [equality_first_row_length n] at width
    omega

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Family