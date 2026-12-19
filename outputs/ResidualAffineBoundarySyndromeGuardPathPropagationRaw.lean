import ResidualAffineBoundarySyndromeGuardPathPropagationBypass

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation.Bypass

open Cslib.Logic.PL
open Factors.Controls (bypass bypass_requires_direct_cover)
open Factors.RawLadder (relabelWire active_relabel moveName stageRow)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire ReachEnd active bySet clash clash_exact valid decoded parse emit exterior)

set_option maxHeartbeats 780000
set_option maxRecDepth 4200

attribute [local irreducible] clash Factors.factor

def tag (n : Nat) : Literal Nat := (3*n+2,true)

def graph (n : Nat) : List Wire := (ladder n).map (relabelWire (moveName n))

def input (n : Nat) : CNF Nat := [tag n] :: Factors.RawLadder.input n

private theorem name_stage_bound {n i : Nat} (hi : i < n) (b : Bool) :
    (moveName n (layerLabel i b)).1 < (tag n).1 := by
  cases b <;> simp [moveName,layerLabel,tag] <;> omega

theorem graph_fresh (n : Nat) : Fresh (tag n) (graph n) := by
  intro w hw l seen
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hw
  rcases Factors.ladder_wire_cases ho with rfl | rfl | ⟨i,hi,b,rfl⟩
  · contradiction
  · contradiction
  · have eq : moveName n (layerLabel i b) = l := Option.some.inj seen
    subst l
    exact (name_stage_bound hi b).ne

theorem graph_no_single {n : Nat} (large : 2 ≤ n) (l : Literal Nat) :
    clash (bySet (graph n) [l]) = false := by
  apply Bool.eq_false_iff.mpr
  intro positive
  have route := (clash_exact _).mp positive
  change ReachEnd (active ((ladder n).map (relabelWire (moveName n))) ([l] : Clause Nat).contains) at route
  rw [active_relabel,ladder_exact] at route
  obtain ⟨b0,h0⟩ := route 0 (by omega)
  obtain ⟨b1,h1⟩ := route 1 (by omega)
  have eq0 : moveName n (layerLabel 0 b0) = l :=
    List.mem_singleton.mp (List.contains_iff_mem.mp h0)
  have eq1 : moveName n (layerLabel 1 b1) = l :=
    List.mem_singleton.mp (List.contains_iff_mem.mp h1)
  have impossible := congrArg Prod.fst (eq0.trans eq1.symm)
  cases b0 <;> cases b1 <;> simp [moveName,layerLabel] at impossible

private theorem graph_total (n : Nat) : (Factors.factor 2 (graph n)).isSome = true :=
  Factors.RawLadder.factor_relabel _ (Factors.ladder_factor_total n)

theorem graph_cover_lower {n : Nat} {g : CNF Nat} (exactCover : Covers (graph n) g) :
    2^n ≤ g.length := by
  let reverse (l : Literal Nat) : Literal Nat := (l.1-(n+1),l.2)
  have revertWire (w : Wire) : (relabelWire reverse ∘ relabelWire (moveName n)) w = w := by
    rcases w with ⟨_ | ⟨v,b⟩,e⟩ <;> simp [relabelWire,reverse,moveName]
  have relabelBack : (graph n).map (relabelWire reverse) = ladder n := by
    have same : relabelWire reverse ∘ relabelWire (moveName n) = id := funext revertWire
    simp only [graph,List.map_map,same,List.map_id_fun,id_eq]
  have original := Factors.RawLadder.covers_relabel exactCover reverse
  rw [relabelBack] at original
  simpa only [List.length_map] using ladder_cover_lower original

theorem prior_factor_declines {n cap : Nat} (small : cap < 2^n) :
    Factors.factor cap (bypass (tag n) (graph n)) = none := by
  cases h : Factors.factor cap (bypass (tag n) (graph n)) with
  | none => rfl
  | some gs =>
    have fresh (w : Wire) (hw : w ∈ graph n) : w.1 ≠ some (tag n) :=
      fun same => graph_fresh n w hw (tag n) same rfl
    obtain ⟨g,capSize,meaning⟩ := bypass_requires_direct_cover fresh h
    have large := graph_cover_lower meaning
    omega

private theorem stage_listed {n i : Nat} (hi : i < n) (b : Bool) :
    stageRow n i b ∈ Factors.RawLadder.input n := by
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩))
  cases b <;> simp

theorem literal_bound {n : Nat} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ Factors.RawLadder.input n) (hl : l ∈ r) : l.1 < (tag n).1 := by
  rcases List.mem_cons.mp hr with rfl | next
  · obtain rfl := List.mem_singleton.mp hl
    simp [tag]
  · rcases List.mem_cons.mp next with rfl | internal
    · obtain rfl := List.mem_singleton.mp hl
      simp [tag]; omega
    · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp internal
      have ilt := List.mem_range.mp hi
      obtain ⟨b,rfl⟩ : ∃ b : Bool, r = stageRow n i b := by
        rcases List.mem_cons.mp h with left | right
        · exact ⟨false,left⟩
        · exact ⟨true,List.mem_singleton.mp right⟩
      rcases List.mem_cons.mp hl with rfl | rest
      · exact name_stage_bound ilt b
      · rcases List.mem_cons.mp rest with rfl | last
        · simp [tag]; omega
        · obtain rfl := List.mem_singleton.mp last
          simp [tag]; omega

private theorem tag_isolated (n : Nat) : occursOutsideUnit (input n) (tag n).1 = false := by
  apply Bool.eq_false_iff.mpr
  rintro found
  obtain ⟨r,hr,hot⟩ := List.any_eq_true.mp found
  rw [Bool.and_eq_true] at hot
  rcases List.mem_cons.mp hr with rfl | old
  · simp at hot
  · obtain ⟨l,hl,same⟩ := List.any_eq_true.mp hot.2
    exact (literal_bound old hl).ne (beq_iff_eq.mp same)

private theorem rail_mentioned {n i : Nat} (hi : i < n) :
    occursOutsideUnit (input n) i = true ∧ occursOutsideUnit (input n) (i+1) = true := by
  have present : stageRow n i false ∈ input n := List.mem_cons_of_mem _ (stage_listed hi false)
  constructor <;> apply List.any_eq_true.mpr
  · exact ⟨stageRow n i false,present,by simp [stageRow]⟩
  · exact ⟨stageRow n i false,present,by simp [stageRow]⟩

theorem preferred_eq {n : Nat} (positive : 0 < n) :
    preferred (input n) = Factors.leadNames (Factors.RawLadder.input n) ++ [(tag n).1] := by
  have left := (rail_mentioned positive).1
  have right : occursOutsideUnit (input n) n = true := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    exact (rail_mentioned (Nat.lt_succ_self j)).2
  have names : (input n).flatMap unitName = [(tag n).1,0,n] := by
    simp [input,Factors.RawLadder.input,List.flatMap_assoc,unitName,stageRow]
  have lead : Factors.leadNames (input n) = Factors.leadNames (Factors.RawLadder.input n) := rfl
  simp only [preferred,lead,isolatedNames,names,List.filter_cons,List.filter_nil,tag_isolated,left,right,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]

private theorem preserve_row {ns : List Nat} {r : Clause Nat} {j : Nat}
    (absent : ∀ l ∈ r, l.1 ≠ j) : parse (ns ++ [j]) r = parse ns r := by
  have same (l : Literal Nat) (hl : l ∈ r) :
      (ns ++ [j]).contains l.1 = ns.contains l.1 := by
    apply Bool.eq_iff_iff.mpr
    simp [absent l hl]
  unfold parse exterior CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior
  rw [List.filter_congr same,List.filter_congr (fun l hl => congrArg Bool.not (same l hl))]

private theorem parse_head {n : Nat} (hn : 0 < n) :
    parse (preferred (input n)) [tag n] = some (some (tag n),(0,1)) := by
  have visibleTag : (preferred (input n)).contains (tag n).1 = true := by
    rw [preferred_eq hn]
    exact List.contains_iff_mem.mpr (List.mem_append_right _ List.mem_cons_self)
  simp only [parse,exterior,CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior,List.filter_cons,List.filter_nil,
    visibleTag,ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
  rfl

private theorem parse_old {n : Nat} (hn : 0 < n) {r : Clause Nat}
    (hr : r ∈ Factors.RawLadder.input n) :
    parse (preferred (input n)) r = parse (Factors.leadNames (Factors.RawLadder.input n)) r := by
  rw [preferred_eq hn]
  exact preserve_row (fun _ hl => (literal_bound hr hl).ne)

theorem input_valid {n : Nat} (hn : 0 < n) : valid (preferred (input n)) (input n) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  rcases List.mem_cons.mp hr with rfl | old
  · simp [parse_head hn]
  · rw [parse_old hn old]
    exact List.all_eq_true.mp (Factors.RawLadder.input_valid n) r old

theorem input_decoded {n : Nat} (hn : 0 < n) :
    decoded (preferred (input n)) (input n) = bypass (tag n) (graph n) := by
  have tail : decoded (preferred (input n)) (Factors.RawLadder.input n) =
      decoded (Factors.leadNames (Factors.RawLadder.input n)) (Factors.RawLadder.input n) := by
    unfold decoded
    apply List.flatMap_congr
    intro r hr
    rw [parse_old hn hr]
  calc
    decoded (preferred (input n)) (input n) =
        (some (tag n),(0,1)) :: decoded (preferred (input n)) (Factors.RawLadder.input n) := by
      change (parse (preferred (input n)) [tag n]).toList ++ _ = _
      rw [parse_head hn]
      rfl
    _ = bypass (tag n) (graph n) := by rw [tail,Factors.RawLadder.input_decoded]; rfl

theorem input_solve_before_fallback {n : Nat} (hn : 2 ≤ n) (width fallback : Nat) :
    ∃ b, attempt width 2 ([],input n) = some b ∧ solveCNF width 2 fallback (input n) = some b := by
  have positive : 0 < n := by omega
  have scopeEq : visible [] (preferred (input n)) = preferred (input n) := by
    change preferred (input n) ++ [] = _
    exact List.append_nil _
  have success : (solveAt 2 ([],input n) (preferred (input n))).isSome = true := by
    simp only [solveAt,scopeEq,input_valid positive,input_decoded positive,ite_true]
    exact bypass_solve_total (graph_fresh n) (graph_no_single hn) (graph_total n)
  have recognized := attempt_discovers (q := ([],input n)) (width := width) List.mem_cons_self success
  cases h : attempt width 2 ([],input n) with
  | none => simp [h] at recognized
  | some b => exact ⟨b,rfl,by simp only [solveCNF,h,Option.orElse_some]⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation.Bypass
