import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoScaffold

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 1650000

def oddRow (i : Nat) : AffineEquation Nat := ⟨[3*i,3*i+1,3*i+2],true⟩

def equations (m : Nat) : XORSAT.System := (List.range m).map oddRow

def privateRows (i : Nat) : CNF Nat :=
  [[(3*i,false),(3*i+2,false)],[(3*i+1,false),(3*i+2,false)]]

def family (m : Nat) (scaffold : CNF Nat) : Mixed :=
  (equations m,(List.range m).flatMap privateRows ++ scaffold)

def links (m : Nat) : CNF Nat :=
  (List.range (m-1)).map fun i => [(3*i+1,false),(3*(i+1),false)]

def chain (m : Nat) : Mixed := family m (links m)

private theorem odd_inj : Function.Injective oddRow := by
  intro i j eq
  have name : 3*i = 3*j := congrArg (fun e : AffineEquation Nat => e.vars.headD 0) eq
  omega

private theorem equations_nodup (m : Nat) : (equations m).Nodup := List.nodup_range.map odd_inj

private theorem tag_of_odd {i v : Nat} (inRow : v ∈ (oddRow i).vars) : v/3 = i := by
  simp only [oddRow,List.mem_cons,List.not_mem_nil,or_false] at inRow
  rcases inRow with rfl | rfl | rfl <;> omega

theorem incidence_family (m : Nat) : incidence (equations m) = triples m := by
  simp only [incidence,equations,triples,List.map_map]
  rfl

theorem family_width {m : Nat} {scaffold : CNF Nat} (width : ProjectedPins.Binary scaffold) :
    ProjectedPins.Binary (family m scaffold).2 := by
  intro r hr
  rcases List.mem_append.mp hr with local_ | extra
  · obtain ⟨i,_,has⟩ := List.mem_flatMap.mp local_
    simp only [privateRows,List.mem_cons,List.not_mem_nil,or_false] at has
    rcases has with rfl | rfl <;> exact le_rfl
  · exact width r extra

private theorem cross_sub_scaffold (m : Nat) (scaffold : CNF Nat) :
    (layout (family m scaffold)).2 ⊆ scaffold := by
  intro r hr
  obtain ⟨live,noOwner⟩ := mem_cross.mp hr
  rcases List.mem_append.mp live with internal | external
  · obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp internal
    have source : oddRow i ∈ equations m := List.mem_map_of_mem hi
    obtain ⟨b,hb,meet⟩ := affine_region_cover source (by simp [oddRow])
    have all := affine_region_closed hb source meet
    have x : 3*i ∈ b := all (by simp [oddRow])
    have y : 3*i+1 ∈ b := all (by simp [oddRow])
    have z : 3*i+2 ∈ b := all (by simp [oddRow])
    simp only [privateRows,List.mem_cons,List.not_mem_nil,or_false] at used
    exact (noOwner ⟨b,hb,by rcases used with rfl | rfl <;> simp [inside,x,y,z]⟩).elim
  · exact external

theorem family_decides (m : Nat) (scaffold : CNF Nat) (width : ProjectedPins.Binary scaffold)
    (external : ∀ v ∈ scaffold.vars, v % 3 ≠ 2) : ∃ b, attempt 1 4 (family m scaffold) = some b := by
  let s := family m scaffold
  have tag (b : Names) (hb : b ∈ (layout s).1) : ∃ i, ∀ v ∈ b, v/3 = i := by
    have inSites : b ∈ regions (triples m) := by
      simpa only [s,family,layout,sites,incidence_family] using hb
    obtain ⟨i,belongs,_⟩ := region_tag inSites
    exact ⟨i,belongs⟩
  apply attempt_of_two_ports (family_width width) (by decide)
  · intro b hb
    obtain ⟨i,hi⟩ := tag b hb
    have unique : (piece s b).1.Nodup := (equations_nodup m).filter _
    have sub : (piece s b).1 ⊆ [oddRow i] := by
      intro e he
      obtain ⟨original,seen⟩ := List.mem_filter.mp he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp original
      obtain ⟨v,source,hit⟩ := List.any_eq_true.mp seen
      have same : j = i := (tag_of_odd source).symm.trans (hi v (List.contains_iff_mem.mp hit))
      simp [same]
    exact unique.length_le_of_subset sub
  · intro b hb
    obtain ⟨i,hi⟩ := tag b hb
    have inSites : b ∈ regions (triples m) := by
      simpa only [s,family,layout,sites,incidence_family] using hb
    have unique : (boundary (layout s).2.distinctVars b).Nodup := (region_unique inSites).filter _
    have sub : boundary (layout s).2.distinctVars b ⊆ [3*i,3*i+1] := by
      intro v hv
      have ⟨fromB,active⟩ := boundary_mem.mp hv
      have inBase := CNF.mem_distinctVars.mp active
      obtain ⟨r,hr,bit,used⟩ := CNF.mem_vars.mp inBase
      have inCross := cross_sub_scaffold m scaffold hr
      have remainder := external v (CNF.mem_vars.mpr ⟨r,inCross,bit,used⟩)
      have division := hi v fromB
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    exact unique.length_le_of_subset sub

private theorem links_width (m : Nat) : ProjectedPins.Binary (links m) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

private theorem links_have_only_ports (m : Nat) (v : Nat) (used : v ∈ (links m).vars) : v % 3 ≠ 2 := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
  rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega

private def mark (skip v : Nat) : Bool := (v % 3 == 2) && (v / 3 != skip)

private theorem marked_row {i j : Nat} : (oddRow j).Holds (mark i) ↔ j ≠ i := by
  simp [AffineEquation.Holds,oddRow,mark,Bool.add_eq_xor,show (3*j)%3 = 0 by omega,
    show (3*j+1)%3 = 1 by omega,show (3*j+2)%3 = 2 by omega,show (3*j+2)/3 = j by omega]

private theorem marked_scaffold (m skip : Nat) : (chain m).2.eval (mark skip) = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro r hr
  rcases List.mem_append.mp hr with internal | external
  · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp internal
    simp only [privateRows,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · simp [Clause.eval_cons,Literal.eval,mark,show (3*i)%3 = 0 by omega]
    · simp [Clause.eval_cons,Literal.eval,mark,show (3*i+1)%3 = 1 by omega]
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp external
    simp [Clause.eval_cons,Literal.eval,mark,show (3*i+1)%3 = 1 by omega]

theorem chain_sat (m : Nat) : Satisfiable (chain m) := by
  refine ⟨mark m,?_,marked_scaffold m m⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact marked_row.mpr (Nat.ne_of_lt (List.mem_range.mp hi))

theorem chain_decided (m : Nat) : attempt 1 4 (chain m) = some true := by
  obtain ⟨b,found⟩ := family_decides m (links m) (links_width m) (links_have_only_ports m)
  exact found.trans (congrArg some ((attempt_exact found).mpr (chain_sat m)))

private theorem all_odd_names_live (m : Nat) (v : Nat) (live : v ∈ XORSAT.labels (chain m).1) :
    v ∈ (chain m).2.vars := by
  obtain ⟨e,he,uses⟩ := XORSAT.mem_labels.mp live
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have row1 : [(3*i,false),(3*i+2,false)] ∈ (chain m).2 :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,by simp [privateRows]⟩)
  have row2 : [(3*i+1,false),(3*i+2,false)] ∈ (chain m).2 :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,by simp [privateRows]⟩)
  simp only [oddRow,List.mem_cons,List.not_mem_nil,or_false] at uses
  rcases uses with rfl | rfl | rfl
  · exact CNF.mem_vars.mpr ⟨_,row1,false,by simp⟩
  · exact CNF.mem_vars.mpr ⟨_,row2,false,by simp⟩
  · exact CNF.mem_vars.mpr ⟨_,row1,false,by simp⟩

theorem chain_project (m : Nat) : AffineRelativeBasis.project (chain m) =
    (PhaseJoin.AffineRows.normalize (XORSAT.labels (equations m)) (equations m),(chain m).2) := by
  have no : AffineAbsorption.hidden (chain m,[]) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨live,absent⟩ := List.mem_filter.mp hv
    simp [all_odd_names_live m v live] at absent
  unfold AffineRelativeBasis.project AffineAbsorption.project
  rw [no]
  rfl

private def canonicalOdd (m i : Nat) : AffineEquation Nat :=
  PhaseJoin.AffineRows.canonical (XORSAT.labels (equations m)) (oddRow i)

private theorem canonical_mark {m i j : Nat} (inRange : i ∈ List.range m) :
    (canonicalOdd m i).Holds (mark j) ↔ i ≠ j := by
  have present : oddRow i ∈ equations m := List.mem_map_of_mem inRange
  have names : (oddRow i).vars ⊆ XORSAT.labels (equations m) := fun v hv =>
    XORSAT.mem_labels.mpr ⟨oddRow i,present,hv⟩
  exact (PhaseJoin.AffineRows.canonical_eval _ (XORSAT.nodup_labels _) names _).trans marked_row

private theorem canonical_unique (m : Nat) : ((List.range m).map (canonicalOdd m)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj eq
  by_contra apart
  have yes := (canonical_mark (j := i) hj).mpr (Ne.symm apart)
  exact (canonical_mark (j := i) hi).mp (eq.symm ▸ yes) rfl

private theorem projected_rows (m : Nat) :
    (AffineRelativeBasis.project (chain m)).1 = (List.range m).map (canonicalOdd m) := by
  rw [chain_project]
  change PhaseJoin.AffineRows.normalize (XORSAT.labels (equations m)) (equations m) = _
  unfold PhaseJoin.AffineRows.normalize
  rw [show (equations m).map (PhaseJoin.AffineRows.canonical (XORSAT.labels (equations m))) =
    (List.range m).map (canonicalOdd m) by simp [equations,canonicalOdd,List.map_map]]
  have keep : ((List.range m).map (canonicalOdd m)).filter PhaseJoin.AffineRows.nontrivial =
      (List.range m).map (canonicalOdd m) := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    simp [canonicalOdd,PhaseJoin.AffineRows.nontrivial,PhaseJoin.AffineRows.canonical,oddRow]
  simp [PhaseJoin.AffineRows.trim,keep,(canonical_unique m).dedup]

theorem chain_global_rank (m : Nat) :
    (AffineRelativeBasis.select (AffineFrameConsequences.hull (chain m).2)
      (AffineRelativeBasis.project (chain m)).1).length = m := by
  let base := (chain m).2
  let known := AffineFrameConsequences.hull base
  let es := (AffineRelativeBasis.project (chain m)).1
  let kept := AffineRelativeBasis.select known es
  have rows : es = (List.range m).map (canonicalOdd m) := projected_rows m
  have size : es.length = m := by simp [rows]
  have unique : es.Nodup := rows.symm ▸ canonical_unique m
  have inEs : kept ⊆ es := by
    intro e he
    exact List.mem_reverse.mp ((AffineRelativeBasis.select_sublist known es).subset he)
  have all : es ⊆ kept := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (rows ▸ he)
    by_contra missing
    have knowledge := AffineFrameConsequences.hull_holds (family_width (links_width m)) (marked_scaffold m i)
    have chosen : kept.Holds (mark i) := by
      intro row hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (rows ▸ inEs hr)
      exact (canonical_mark hj).mpr (fun same => missing (same ▸ hr))
    have model := (AffineRelativeBasis.select_exact known es _ knowledge).mp chosen
    exact (canonical_mark hi).mp (model _ he) rfl
  exact Nat.le_antisymm ((AffineRelativeBasis.select_length known es).trans_eq size)
    (size.symm.trans_le (unique.length_le_of_subset all))

theorem chain_global_declines {m k : Nat} (over : k < m) :
    AffineRelativeBasis.solveRank k (chain m) = none := by
  have thin := family_width (m := m) (links_width m)
  have width : (chain m).2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  let core := (AffineRelativeBasis.project (chain m)).1
  let base := (chain m).2
  let known := AffineFrameConsequences.hull base
  have live : XORSAT.solve (core ++ known) = true := by
    obtain ⟨a,model,ordinary⟩ := (AffineRelativeBasis.project_sat (chain m)).mpr (chain_sat m)
    exact (XORSAT.solve_eq_true_iff _).mpr
      ⟨a,(AffineRelativeBasis.holds_append _ _ _).mpr ⟨model,AffineFrameConsequences.hull_holds thin ordinary⟩⟩
  change (if (chain m).2.all AffineBinaryAbsorption.binary then
    AffineRelativeBasis.solveGiven k (AffineRelativeBasis.project (chain m)) known else none) = none
  rw [ite_eq_left width]
  change (if XORSAT.solve (core ++ known) then
    AffineRelativeBasis.solveBudget k (AffineRelativeBasis.select known core,base) else some false) = none
  rw [ite_eq_left live]
  cases h : AffineRelativeBasis.solveBudget k (AffineRelativeBasis.select known core,base) with
  | none => rfl
  | some b =>
    have fit := ((AffineRelativeBasis.solveBudget_domain k
      (AffineRelativeBasis.select known core,base)).mp (by rw [h]; rfl)).1
    change (AffineRelativeBasis.select known core).length ≤ k at fit
    have size : (AffineRelativeBasis.select known core).length = m := chain_global_rank m
    omega

theorem chain_presentation_lower (m : Nat) (alternative : XORSAT.System)
    (exact : AffineRelativeBasis.Presents (AffineFrameConsequences.hull (chain m).2)
      (AffineRelativeBasis.project (chain m)).1 alternative) :
    m ≤ alternative.length := by
  by_contra tooShort
  have miss := chain_global_declines (Nat.lt_of_not_ge tooShort)
  have yes := (AffineRelativeBasis.solveRank_domain alternative.length (chain m)).mpr
    ⟨family_width (links_width m),Or.inr ⟨alternative,le_rfl,exact⟩⟩
  simp [miss] at yes

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
