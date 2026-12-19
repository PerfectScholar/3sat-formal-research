import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextComponent
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTablesFullProjection

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 650000
attribute [local irreducible] AffineWidthTwo.replace AffineFrameConsequences.hull translate
  ComponentBinary.translate compress ComponentBinary.compress layout Raw.decode collect

def gates : List AffineCertificate.Gate := [(0,1,6,false),(6,2,3,false),(20,21,22,true)]

def outside (paired : Bool) : CNF Nat :=
  [[(0,false),(4,true)],[(0,true),(4,false)],[(1,false),(4,true)],
    if paired then [(1,true),(4,false)] else [(1,false),(4,true)],
    [(2,true),(5,true)],[(3,true),(5,true)]]

def choice : CNF Nat :=
  [[(20,false),(21,false)],[(20,false),(22,false)],[(21,false),(22,false)]]

def frame (paired : Bool) : CNF Nat := outside paired ++ choice

def formula (paired : Bool) : CNF Nat := AffineScopedImage.reify gates (frame paired)

def decoded (paired : Bool) : Mixed := ((AffineScopedImage.repeated gates).dedup,frame paired)

theorem binary_frame (paired : Bool) : ProjectedPins.Binary (frame paired) := by
  have all : (frame paired).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases paired <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)

theorem decoded_raw (paired : Bool) : Raw.decode (formula paired) = decoded paired :=
  Raw.decode_reify _ _ (binary_frame paired)

theorem input_width (paired : Bool) : ∀ r ∈ formula paired, r.length ≤ 3 := by
  have all : (formula paired).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by
    cases paired <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)


def mainNames : Names := [0,1,2,3]
def oddNames : Names := [20,21,22]
def mainRow : AffineEquation Nat := ⟨mainNames,false⟩
def oddRow : AffineEquation Nat := ⟨oddNames,true⟩
def mainPart : XORSAT.System := [mainRow]
def oddPart : XORSAT.System := [oddRow]

def projected (paired : Bool) : Mixed := (mainPart ++ oddPart,frame paired)

theorem projection_shape (paired : Bool) : LocalRank.project (decoded paired) [] = projected paired := by
  cases paired <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem groups : sites (mainPart ++ oddPart) = [oddNames,mainNames] := by decide +kernel

private theorem pieces :
    ComponentBinary.component (mainPart ++ oddPart) mainNames = mainPart ∧
    ComponentBinary.component (mainPart ++ oddPart) oddNames = oddPart := by decide +kernel

private theorem no_constants : ComponentBinary.constants (mainPart ++ oddPart) = [] := by decide +kernel

private theorem check_holds {f : XORSAT.System} {a : Nat → Bool}
    (checked : f.all (fun e => Decidable.decide (e.Holds a)) = true) : f.Holds a :=
  fun e used => of_decide_eq_true (List.all_eq_true.mp checked e used)

private theorem majority_declines {f : XORSAT.System} {a b c : Nat → Bool}
    (first : f.Holds a) (second : f.Holds b) (third : f.Holds c)
    (missing : ¬ f.Holds (fun v => BoundaryStates.majority (a v) (b v) (c v))) :
    AffineWidthTwo.replace f = none := by
  cases computed : AffineWidthTwo.replace f with
  | none => rfl
  | some g =>
    obtain ⟨shape,equivalent⟩ := (AffineWidthTwo.replace_spec f g).mp computed
    have narrow : AffineWidthTwo.Narrow g := shape ▸ AffineWidthTwo.consequences_narrow f
    have witness := AffineWidthTwo.majorityClosed_narrow narrow a b c
      ((equivalent _).mp first) ((equivalent _).mp second) ((equivalent _).mp third)
    exact (missing ((equivalent _).mpr witness)).elim

private def wordsEven : List Names := [[5],[0,2,4,5],[0,3,4,5]]
private def wordsOdd : List Names := [[5,20],[5,21],[5,22]]

private theorem no_main_plain : AffineWidthTwo.replace mainPart = none := by
  apply majority_declines (a := ([5] : Names).contains) (b := ([0,2,4,5] : Names).contains)
    (c := ([0,3,4,5] : Names).contains)
  · exact check_holds (by decide +kernel)
  · exact check_holds (by decide +kernel)
  · exact check_holds (by decide +kernel)
  · intro accepts
    exact (by decide +kernel : ¬ mainRow.Holds (fun v =>
      BoundaryStates.majority (([5] : Names).contains v) (([0,2,4,5] : Names).contains v)
        (([0,3,4,5] : Names).contains v))) (accepts mainRow List.mem_cons_self)

private theorem no_odd_plain : AffineWidthTwo.replace oddPart = none := by
  apply majority_declines (a := ([5,20] : Names).contains) (b := ([5,21] : Names).contains)
    (c := ([5,22] : Names).contains)
  · exact check_holds (by decide +kernel)
  · exact check_holds (by decide +kernel)
  · exact check_holds (by decide +kernel)
  · intro accepts
    exact (by decide +kernel : ¬ oddRow.Holds (fun v =>
      BoundaryStates.majority (([5,20] : Names).contains v) (([5,21] : Names).contains v)
        (([5,22] : Names).contains v))) (accepts oddRow List.mem_cons_self)

def mainFacts (paired : Bool) := onBlock (frameFacts (frame paired)) mainNames

def oddFacts (paired : Bool) := onBlock (frameFacts (frame paired)) oddNames

private theorem no_odd_context (paired : Bool) : AffineWidthTwo.replace (oddPart ++ oddFacts paired) = none := by
  have checks : wordsOdd.all (fun w => (frame paired).eval w.contains &&
      oddPart.all (fun e => Decidable.decide (e.Holds w.contains))) = true := by
    cases paired <;> decide +kernel
  have both (w : Names) (listed : w ∈ wordsOdd) : (oddPart ++ oddFacts paired).Holds w.contains := by
    obtain ⟨binary,affine⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks w listed)
    exact (AffineRelativeBasis.holds_append _ _ _).mpr ⟨check_holds affine,
      fun e he => frame_facts_hold binary e (on_block_iff.mp he).1⟩
  apply majority_declines (both [5,20] (by decide)) (both [5,21] (by decide)) (both [5,22] (by decide))
  intro model
  exact (by decide +kernel : ¬ oddRow.Holds (fun v =>
    BoundaryStates.majority (([5,20] : Names).contains v) (([5,21] : Names).contains v)
      (([5,22] : Names).contains v))) (model oddRow (List.mem_append_left _ List.mem_cons_self))

theorem directional_retains_main : AffineWidthTwo.replace (mainPart ++ mainFacts false) = none := by
  have checks : wordsEven.all (fun w => (frame false).eval w.contains &&
      mainPart.all (fun e => Decidable.decide (e.Holds w.contains))) = true := by decide +kernel
  have both (w : Names) (listed : w ∈ wordsEven) : (mainPart ++ mainFacts false).Holds w.contains := by
    obtain ⟨binary,affine⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks w listed)
    exact (AffineRelativeBasis.holds_append _ _ _).mpr ⟨check_holds affine,
      fun e he => frame_facts_hold binary e (on_block_iff.mp he).1⟩
  apply majority_declines (both [5] (by decide)) (both [0,2,4,5] (by decide)) (both [0,3,4,5] (by decide))
  intro model
  exact (by decide +kernel : ¬ mainRow.Holds (fun v =>
    BoundaryStates.majority (([5] : Names).contains v) (([0,2,4,5] : Names).contains v)
      (([0,3,4,5] : Names).contains v))) (model mainRow (List.mem_append_left _ List.mem_cons_self))

private def equality : AffineEquation Nat := ⟨[0,1],false⟩
private def secondPair : AffineEquation Nat := ⟨[2,3],false⟩

theorem no_internal_main_clauses (paired : Bool) : (piece (projected paired) mainNames).2 = [] := by
  cases paired <;> decide +kernel

private theorem pair_exact (a : Nat → Bool) (u v : Nat) :
    (⟨[u,v],false⟩ : AffineEquation Nat).Holds a ↔ a u = a v := by
  cases x : a u <;> cases y : a v <;> simp [AffineEquation.Holds,Bool.add_eq_xor,x,y]

theorem external_path_equates (a : Nat → Bool) (model : (frame true).eval a = true) :
    equality.Holds a := by
  have parts : (equation (0,4,false)).eval a = true ∧ (equation (1,4,false)).eval a = true ∧
      ([[(2,true),(5,true)],[(3,true),(5,true)]] ++ choice : CNF Nat).eval a = true := by
    change (equation (0,4,false) ++ (equation (1,4,false) ++
      ([[(2,true),(5,true)],[(3,true),(5,true)]] ++ choice : CNF Nat))).eval a = true at model
    simpa only [CNF.eval_append,Bool.and_eq_true] using model
  have left : a 0 = a 4 := (equation_exact _ _).mp parts.1
  have right : a 1 = a 4 := (equation_exact _ _).mp parts.2.1
  exact (pair_exact a 0 1).mpr (left.trans right.symm)

private theorem rewrite_pair (a : Nat → Bool) (h : a 0 = a 1) :
    mainRow.Holds a ↔ secondPair.Holds a := by
  simp only [AffineEquation.Holds,mainRow,mainNames,secondPair,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Bool.add_eq_xor,h]
  cases a 1 <;> cases a 2 <;> cases a 3 <;> decide

theorem paired_removes_main : (translate mainPart (mainFacts true)).1 = [] := by
  apply translate_with_local_facts (used := [equality]) (binary_frame true)
  · intro e used
    obtain rfl := List.mem_singleton.mp used
    exact Nat.le_refl _
  · intro e used
    obtain rfl := List.mem_singleton.mp used
    have all : equality.vars.all (fun v => (frame true).vars.contains v && mainNames.contains v) = true := by
      decide +kernel
    exact ⟨fun v h => List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all v h)).1,
      fun v h => List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all v h)).2⟩
  · intro a model e used
    obtain rfl := List.mem_singleton.mp used
    exact external_path_equates a model
  · refine ⟨[equality,secondPair],?_,fun a => ?_⟩
    · have check : ([equality,secondPair] : XORSAT.System).all
        (fun e => Decidable.decide (e.vars.length ≤ 2)) = true := by decide +kernel
      exact fun e he => of_decide_eq_true (List.all_eq_true.mp check e he)
    · simp only [mainPart,AffineSystem.Holds,List.cons_append,List.nil_append,List.forall_mem_cons,
        List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨fun ⟨wide,eq⟩ => ⟨eq,(rewrite_pair a ((pair_exact a 0 1).mp eq)).mp wide⟩,
        fun ⟨eq,other⟩ => ⟨(rewrite_pair a ((pair_exact a 0 1).mp eq)).mpr other,eq⟩⟩

private def unreduced (paired : Bool) : Mixed := (oddPart ++ mainPart,frame paired)

private theorem plain_shape (paired : Bool) : ComponentBinary.compress (decoded paired) = unreduced paired := by
  have main : ComponentBinary.translate mainPart = (mainPart,([] : CNF Nat)) := by
    rw [ComponentBinary.translate,no_main_plain,Option.elim_none]
  have odd : ComponentBinary.translate oddPart = (oddPart,([] : CNF Nat)) := by
    rw [ComponentBinary.translate,no_odd_plain,Option.elim_none]
  rw [ComponentBinary.compress,projection_shape]
  simp only [projected,ComponentBinary.packets,groups,List.map_cons,List.map_nil,pieces.1,pieces.2,
    odd,main,no_constants,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_nil,unreduced]

private theorem projected_sat (paired : Bool) : Satisfiable (projected paired) := by
  let a := ([5,20] : Names).contains
  have aff : (mainPart ++ oddPart).Holds a := check_holds (by decide +kernel)
  refine ⟨a,aff,?_⟩
  cases paired <;> decide +kernel

theorem raw_satisfiable (paired : Bool) : (formula paired).Satisfiable := by
  apply (Raw.decode_sat _).mp
  rw [decoded_raw,←BeforePhases.project_sat (decoded paired) [],projection_shape]
  exact projected_sat paired


private theorem directional_shape : compress (decoded false) = unreduced false := by
  have main : translate mainPart (onBlock (frameFacts (frame false)) mainNames) =
      (mainPart,([] : CNF Nat)) := by
    rw [translate, ← mainFacts,directional_retains_main,Option.elim_none]
  have odd : translate oddPart (onBlock (frameFacts (frame false)) oddNames) =
      (oddPart,([] : CNF Nat)) := by
    rw [translate, ← oddFacts,no_odd_context,Option.elim_none]
  unfold compress
  rw [projection_shape]
  simp only [assemble,packets,projected,groups,List.map_cons,List.map_nil,pieces.1,pieces.2,
    odd,main,no_constants,List.flatMap_cons,List.flatMap_nil,List.nil_append,
    List.append_nil,unreduced]

private def emitted : CNF Nat := (translate mainPart (mainFacts true)).2

private theorem paired_shape : compress (decoded true) = (oddPart,frame true ++ emitted) := by
  have odd : translate oddPart (onBlock (frameFacts (frame true)) oddNames) =
      (oddPart,([] : CNF Nat)) := by
    rw [translate, ← oddFacts,no_odd_context,Option.elim_none]
  have main : (translate mainPart (onBlock (frameFacts (frame true)) mainNames)).1 = [] :=
    paired_removes_main
  unfold compress
  rw [projection_shape]
  simp only [assemble,packets,projected,groups,List.map_cons,List.map_nil,pieces.1,pieces.2,
    odd,main,no_constants,List.flatMap_cons,List.flatMap_nil,
    List.nil_append,List.append_nil,emitted,mainFacts]

private def outerWords : List Names :=
  [[5],[2,5],[3,5],[2,3,5],[0,1,4,5],[0,1,2,4,5],[0,1,3,4,5],[0,1,2,3,4,5]]

private theorem old_ports (paired : Bool) :
    boundary (layout (unreduced paired)).2.distinctVars mainNames = mainNames := by
  cases paired <;> decide +kernel

private theorem enough_exterior (paired : Bool) :
    4 < (ProjectedPins.projection (layout (unreduced paired)).2
      (boundary (layout (unreduced paired)).2.distinctVars mainNames)).length := by
  rw [old_ports]
  have frameEq : (layout (unreduced paired)).2 = outside paired := by cases paired <;> decide +kernel
  rw [frameEq]
  have thin : ProjectedPins.Binary (outside paired) :=
    fun r used => binary_frame paired r (List.mem_append_left _ used)
  let stamps := outerWords.map (fun a => stamp mainNames a.contains)
  have spread : stamps.Nodup := by decide +kernel
  have models : outerWords.all (fun a => (outside paired).eval a.contains) = true := by
    cases paired <;> decide +kernel
  have included : stamps ⊆ ProjectedPins.projection (outside paired) mainNames := by
    intro report used
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp used
    exact (ProjectedPins.projection_exact thin _ _).mpr ⟨a.contains,List.all_eq_true.mp models a ha,rfl⟩
  have prior := spread.length_le_of_subset included
  have size : stamps.length = 8 := by decide +kernel
  omega

private theorem unreduced_declines (paired : Bool) (rank held width : Nat) :
    Saturation.attempt rank 4 held width (unreduced paired) = none := by
  have place : mainNames ∈ (layout (unreduced paired)).1 := by cases paired <;> decide +kernel
  have aff : (oddPart ++ mainPart).Holds ([20] : Names).contains := check_holds (by decide +kernel)
  have live : XORSAT.Satisfiable (unreduced paired).1 := ⟨_,aff⟩
  rw [Saturation.attempt,ComponentBinary.collect_none_of_large_projection
    (binary_frame paired) live place (enough_exterior paired),Option.bind_none]

theorem unassisted_declines (paired : Bool) (rank held width : Nat) :
    ComponentBinary.attempt rank 4 held width (formula paired) = none := by
  rw [ComponentBinary.attempt,decoded_raw,ComponentBinary.attemptMixed,plain_shape]
  exact unreduced_declines paired rank held width

theorem directional_declines (rank held width : Nat) :
    ContextComponent.attempt rank 4 held width (formula false) = none := by
  rw [ContextComponent.attempt,decoded_raw,ContextComponent.attemptMixed,directional_shape]
  exact unreduced_declines false rank held width

private theorem emitted_scope : emitted.vars ⊆ mainNames := by
  intro v seen
  obtain ⟨e,he,member⟩ := XORSAT.mem_labels.mp (translate_names mainPart (mainFacts true) seen)
  rcases List.mem_append.mp he with row | localFact
  · obtain rfl := List.mem_singleton.mp row
    exact member
  · exact (on_block_iff.mp localFact).2 member

attribute [local irreducible] cross

private theorem odd_no_external_names {more : CNF Nat} (scope : more.vars ⊆ mainNames) :
    boundary (cross [oddNames] (frame true ++ more)).distinctVars oddNames = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨inBlock,occurs⟩ := boundary_mem.mp hv
  obtain ⟨row,hr,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp occurs)
  obtain ⟨original,external⟩ := mem_cross.mp hr
  have wide : v = 20 ∨ v = 21 ∨ v = 22 := by simpa [oddNames] using inBlock
  rcases List.mem_append.mp original with left | right
  · rcases List.mem_append.mp left with wire | localRow
    · have outsideNames : (outside true).vars.all (fun n => Decidable.decide (n ≤ 5)) = true :=
        by decide +kernel
      have read := CNF.mem_vars.mpr ⟨row,wire,b,lit⟩
      have small := of_decide_eq_true (List.all_eq_true.mp outsideNames v read)
      omega
    · have all : choice.all (LocalRank.inside oddNames) = true := by decide +kernel
      exact external ⟨oddNames,List.mem_cons_self,List.all_eq_true.mp all row localRow⟩
  · have small := scope (CNF.mem_vars.mpr ⟨row,right,b,lit⟩)
    simp [mainNames] at small
    omega

private theorem odd_boundary_empty {more : CNF Nat} (scope : more.vars ⊆ mainNames) :
    ∀ b ∈ (layout (oddPart,frame true ++ more)).1,
      boundary (layout (oddPart,frame true ++ more)).2.distinctVars b = [] := by
  have sites_eq : sites oddPart = [oddNames] := by decide +kernel
  have assembled : layout (oddPart,frame true ++ more) = ([oddNames],cross [oddNames] (frame true ++ more)) := by
    rw [layout]
    change (sites oddPart,cross (sites oddPart) (frame true ++ more)) = _
    rw [sites_eq]
  intro b used
  rw [assembled] at used ⊢
  obtain rfl := List.mem_singleton.mp used
  exact odd_no_external_names scope

private theorem rank_after {block : Names} :
    (piece (compress (decoded true)) block).1.length ≤ 1 := by
  rw [paired_shape]
  change (oddPart.filter (touches block)).length ≤ 1
  exact List.length_filter_le ..

theorem paired_accepts (held width : Nat) :
    ContextComponent.attempt 1 4 held width (formula true) = some true := by
  have thin := compress_binary (s := decoded true) (binary_frame true)
  obtain ⟨answer,report⟩ := LocalRank.attempt_of_two_ports (k := 1) (cap := 4) thin (by decide)
    (fun _ _ => rank_after) (fun b used => by
      rw [paired_shape] at used ⊢
      rw [odd_boundary_empty emitted_scope b used]
      decide)
  have complete := Saturation.attempt_retains (Alias.attempt_retains (Closure.attempt_retains
    (Consensus.attempt_retains (Tables.attempt_retains (held := held) (width := width) report))))
  have verdict : ContextComponent.attempt 1 4 held width (formula true) = some answer := by
    simpa only [ContextComponent.attempt,decoded_raw,ContextComponent.attemptMixed] using complete
  exact verdict.trans (congrArg some ((ContextComponent.attempt_exact verdict).mpr (raw_satisfiable true)))

theorem paired_combined_accepts (held width : Nat) :
    ContextComponent.solveCNF 1 4 held width (formula true) = some true := by
  have done : attemptMixed 1 4 held width (Raw.decode (formula true)) = some true :=
    paired_accepts held width
  simp only [ContextComponent.solveCNF,ContextComponent.solveDecoded,done,Option.orElse_some]

theorem matched_path_control (held width : Nat) :
    ComponentBinary.attempt 1 4 held width (formula true) = none ∧
      ContextComponent.attempt 1 4 held width (formula true) = some true ∧
      ContextComponent.attempt 1 4 held width (formula false) = none ∧ (formula false).Satisfiable :=
  ⟨unassisted_declines true 1 held width,paired_accepts held width,directional_declines 1 held width,raw_satisfiable false⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent.Control
