import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTablesFullProjection

/-! A single private parity pair gives a large exterior projection with a small true relation. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.PhaseBarrier

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.Components (discover_mem)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 750000
attribute [local irreducible] collect gather finish layout observe observeSite ProjectedPins.viable

def gates (n : Nat) : List AffineCertificate.Gate :=
  (List.range n).map fun i => (i,n,n+1,false)

def guard (n : Nat) : Nat := n+2

def scaffold (n : Nat) : CNF Nat := (List.range n).map fun i => [(i,true),(guard n,true)]

def formula (n : Nat) : CNF Nat := AffineScopedImage.reify (gates n) (scaffold n)

def extracted (n : Nat) : Mixed := ((AffineScopedImage.repeated (gates n)).dedup,scaffold n)

private theorem binary_scaffold (n : Nat) : ProjectedPins.Binary (scaffold n) := by
  intro row used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_refl 2

theorem decoded (n : Nat) : Raw.decode (formula n) = extracted n :=
  decode_reify _ _ (binary_scaffold n)

theorem formula_width (n : Nat) : ∀ row ∈ formula n, row.length ≤ 3 := by
  intro row used
  change row ∈ (gates n).flatMap AffineCertificate.rows ++ scaffold n at used
  rcases List.mem_append.mp used with left | right
  · obtain ⟨⟨x,y,z,bit⟩,_,known⟩ := List.mem_flatMap.mp left
    simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl | rfl | rfl | rfl <;> exact Nat.le_refl 3
  · exact (binary_scaffold n row right).trans (by decide)

private theorem equations {n : Nat} {e : AffineEquation Nat} :
    e ∈ (extracted n).1 ↔ ∃ i < n, e = ⟨[i,n,n+1],false⟩ := by
  change e ∈ (AffineScopedImage.repeated (gates n)).dedup ↔ _
  rw [List.mem_dedup]
  simp only [AffineScopedImage.repeated,List.mem_flatMap,List.mem_replicate,gates,List.mem_map,
    List.mem_range]
  constructor
  · rintro ⟨g,⟨i,small,rfl⟩,_,same⟩
    exact ⟨i,small,same⟩
  · rintro ⟨i,small,rfl⟩
    exact ⟨(i,n,n+1,false),⟨i,small,rfl⟩,by decide,rfl⟩

private theorem guard_absent_of_site {n : Nat} {block : Names}
    (site : block ∈ sites (extracted n).1) : guard n ∉ block := by
  intro inserted
  have active := Blocks.block_scope (discover_mem.mp site) inserted
  obtain ⟨row,hr,s,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1)
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,small,rfl⟩ := equations.mp he
  simp only [incidenceRow,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at lit
  obtain ⟨v,vIn,eq⟩ := lit
  have name := congrArg Prod.fst eq
  rcases vIn with rfl | rfl | rfl
  all_goals (dsimp [guard] at name; omega)

private theorem exterior_exact (n : Nat) : (layout (extracted n)).2 = scaffold n := by
  unfold layout
  change cross (sites (extracted n).1) (scaffold n) = scaffold n
  apply List.filter_eq_self.mpr
  intro row used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  have absent : ((sites (extracted n).1).any fun b => inside b [(i,true),(guard n,true)]) = false := by
    apply Bool.eq_false_iff.mpr
    intro placed
    obtain ⟨b,site,inside⟩ := List.any_eq_true.mp placed
    exact guard_absent_of_site site (inside_mem inside (l := (guard n,true)) (by simp))
  simp [absent]

private theorem all_public_in_one_site (n : Nat) (positive : 0 < n) :
    ∃ block ∈ (layout (extracted n)).1, List.range n ⊆ block := by
  let first : AffineEquation Nat := ⟨[0,n,n+1],false⟩
  have present : first ∈ (extracted n).1 := equations.mpr ⟨0,positive,rfl⟩
  have live : n ∈ (incidence (extracted n).1).vars := by
    exact CNF.mem_vars.mpr ⟨incidenceRow first,List.mem_map_of_mem present,true,by simp [first,incidenceRow]⟩
  obtain ⟨block,member,privateName⟩ := region_cover live
  refine ⟨block,?_,?_⟩
  · rw [layout]
    exact member
  · intro i used
    have existsEq : (⟨[i,n,n+1],false⟩ : AffineEquation Nat) ∈ (extracted n).1 :=
      equations.mpr ⟨i,List.mem_range.mp used,rfl⟩
    have touchesHub : touches block (⟨[i,n,n+1],false⟩ : AffineEquation Nat) = true := by
      exact List.any_eq_true.mpr ⟨n,by simp,List.contains_iff_mem.mpr privateName⟩
    exact affine_region_closed member existsEq touchesHub (by simp)

private theorem extends_exterior (n : Nat) (a : Nat → Bool) :
    (scaffold n).eval (fun i => if i = guard n then true else a i) = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro row used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  apply (Clause.eval_eq_true_iff _ _).mpr
  exact ⟨(guard n,true),by simp,by simp⟩

private theorem scaffold_public {n i : Nat} (someIndex : i < n) :
    i ∈ (scaffold n).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  exact CNF.mem_vars.mpr ⟨_,List.mem_map_of_mem (List.mem_range.mpr someIndex),true,by simp⟩

private theorem ports_exact {n : Nat} {block : Names} (site : block ∈ (layout (extracted n)).1)
    (allPublic : List.range n ⊆ block) :
    ∀ v, v ∈ boundary (scaffold n).distinctVars block ↔ v < n := by
  intro v
  constructor
  · intro port
    obtain ⟨inSite,inFrame⟩ := boundary_mem.mp port
    obtain ⟨row,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp inFrame)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact List.mem_range.mp hi
    · have seen : block ∈ sites (extracted n).1 := by simpa only [layout] using site
      exact (guard_absent_of_site seen inSite).elim
  · intro small
    exact boundary_mem.mpr ⟨allPublic (List.mem_range.mpr small),scaffold_public small⟩

theorem one_site_has_full_projection (n : Nat) (positive : 0 < n) :
    ∃ block ∈ (layout (extracted n)).1,
      let ports := boundary (layout (extracted n)).2.distinctVars block
      (ProjectedPins.projection (layout (extracted n)).2 ports).length = 2^n := by
  obtain ⟨block,site,allPublic⟩ := all_public_in_one_site n positive
  refine ⟨block,site,?_⟩
  rw [exterior_exact]
  let ports := boundary (scaffold n).distinctVars block
  have exactPorts := ports_exact site allPublic
  have incident : block ∈ regions (incidence (extracted n).1) := by simpa only [layout,sites] using site
  have nd : ports.Nodup := (region_unique incident).filter _
  have length : ports.length = n := by
    have coords : ∀ v, v ∈ ports ↔ v ∈ List.range n := fun v => (exactPorts v).trans List.mem_range.symm
    have le := nd.length_le_of_subset (fun v hv => (coords v).mp hv)
    have ge := (List.nodup_range (n := n)).length_le_of_subset (fun v hv => (coords v).mpr hv)
    rw [List.length_range] at le ge
    exact Nat.le_antisymm le ge
  have complete : ∀ a : Nat → Bool, ∃ w, (scaffold n).eval w = true ∧ ∀ v ∈ ports, w v = a v := by
    intro a
    refine ⟨fun i => if i = guard n then true else a i,extends_exterior n a,?_⟩
    intro v hv
    have small := (exactPorts v).mp hv
    have different : v ≠ guard n := by unfold guard; omega
    simp [different]
  change (ProjectedPins.projection (scaffold n) ports).length = 2^n
  rw [full_projection (binary_scaffold n) nd complete,allStamps_count,length]

private def exampleModel (n : Nat) (v : Nat) : Bool := if v = guard n then true else false

private theorem has_model (n : Nat) :
    PhaseJoin.AffineClauseVolume.Satisfiable (extracted n) := by
  refine ⟨exampleModel n,?_,?_⟩
  · intro e he
    obtain ⟨i,small,rfl⟩ := equations.mp he
    have different : i ≠ guard n := by unfold guard; omega
    have hub1 : n ≠ guard n := by unfold guard; omega
    have hub2 : n+1 ≠ guard n := by unfold guard; omega
    simp [AffineEquation.Holds,exampleModel,different,hub1,hub2,Bool.add_eq_xor]
  · exact extends_exterior n (fun _ => false)

theorem formula_satisfiable (n : Nat) : (formula n).Satisfiable :=
  (Raw.decode_sat _).mp ((decoded n).symm ▸ has_model n)

private theorem local_piece {n : Nat} {block : Names} (site : block ∈ (layout (extracted n)).1)
    (present : List.range n ⊆ block) : piece (extracted n) block = ((extracted n).1,[]) := by
  unfold piece
  refine Prod.ext ?_ ?_
  · apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨i,small,rfl⟩ := equations.mp he
    exact List.any_eq_true.mpr ⟨i,by simp,List.contains_iff_mem.mpr (present (List.mem_range.mpr small))⟩
  · apply List.filter_eq_nil_iff.mpr
    intro row used contained
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show row ∈ scaffold n from used)
    have found : block ∈ sites (extracted n).1 := by simpa only [layout] using site
    exact guard_absent_of_site found (inside_mem contained (l := (guard n,true)) (by simp))

private theorem parity_value (w : Nat → Bool) (i n : Nat) :
    (⟨[i,n,n+1],false⟩ : AffineEquation Nat).Holds w ↔ w i = (w n ^^ w (n+1)) := by
  cases hi : w i <;> cases hn : w n <;> cases hp : w (n+1) <;>
    simp [AffineEquation.Holds,Bool.add_eq_xor,hi,hn,hp]

theorem uniform_site_relation {n : Nat} (positive : 0 < n) {block : Names}
    (site : block ∈ (layout (extracted n)).1) (present : List.range n ⊆ block) (a : Nat → Bool) :
    Extends (piece (extracted n) block) (boundary (scaffold n).distinctVars block) a ↔
      ∀ i < n, a i = a 0 := by
  rw [local_piece site present]
  have ports := ports_exact site present
  constructor
  · rintro ⟨w,affine,_,agrees⟩ i small
    have right := (parity_value w 0 n).mp (affine _ (equations.mpr ⟨0,positive,rfl⟩))
    have left := (parity_value w i n).mp (affine _ (equations.mpr ⟨i,small,rfl⟩))
    exact (agrees i ((ports i).mpr small)).symm.trans
      (left.trans (right.symm.trans (agrees 0 ((ports 0).mpr positive))))
  · intro uniform
    let witness (v : Nat) := if v = n then a 0 else if v = n+1 then false else a v
    refine ⟨witness,?_,rfl,?_⟩
    · intro e used
      obtain ⟨i,small,rfl⟩ := equations.mp used
      apply (parity_value witness i n).mpr
      have notHub : i ≠ n := by omega
      have notOther : i ≠ n+1 := by omega
      have different : n+1 ≠ n := by omega
      simpa [witness,notHub,notOther,different] using uniform i small
    · intro v used
      have small := (ports v).mp used
      have notHub : v ≠ n := by omega
      have notOther : v ≠ n+1 := by omega
      simp [witness,notHub,notOther]

theorem accepted_phases_two {n rank cap : Nat} (positive : 0 < n) {block : Names}
    (site : block ∈ (layout (extracted n)).1) (present : List.range n ⊆ block) {r : Report}
    (found : observe rank cap (scaffold n) (piece (extracted n) block)
      (boundary (scaffold n).distinctVars block) = some r) : r.2.2.length = 2 := by
  let ports := boundary (scaffold n).distinctVars block
  have shape : r.1 = ports := (observe_data found).1
  have binary := binary_scaffold n
  have localBinary := piece_width (s := extracted n) binary block
  have read := observe_ready found binary
  have law (a : Nat → Bool) (exterior : (scaffold n).eval a = true) :
      stamp ports a ∈ r.2.2 ↔ ∀ i < n, a i = a 0 := by
    simpa only [shape] using (observe_exact found binary localBinary exterior).trans
      (uniform_site_relation positive site present a)
  have portLaw := ports_exact site present
  let constant (bit : Bool) := stamp ports (fun _ => bit)
  have permitted (bit : Bool) : constant bit ∈ r.2.2 := by
    let a (v : Nat) := if v = guard n then true else bit
    have agreement (v : Nat) (used : v < n) : a v = bit := by
      have different : v ≠ guard n := by unfold guard; omega
      simp [a,different]
    have accepted := (law a (extends_exterior n _)).mpr
      (fun i small => (agreement i small).trans (agreement 0 positive).symm)
    have same : stamp ports a = constant bit := by
      unfold stamp constant
      exact List.map_congr_left (fun i hi => Prod.ext rfl (agreement i ((portLaw i).mp hi)))
    rwa [same] at accepted
  have noOther : r.2.2 ⊆ [constant false,constant true] := by
    intro p used
    have feasible := read.2 used
    rw [read.1,shape] at feasible
    obtain ⟨a,model,stampEq⟩ := (ProjectedPins.projection_exact binary ports p).mp feasible
    change p = stamp ports a at stampEq
    have accepted : stamp ports a ∈ r.2.2 := stampEq ▸ used
    have uniform := (law a model).mp accepted
    have same : p = constant (a 0) := stampEq.trans (List.map_congr_left
      (fun i hi => Prod.ext rfl (uniform i ((portLaw i).mp hi))))
    rw [same]
    cases a 0 <;> simp
  have distinct : constant false ≠ constant true := by
    intro same
    have used : (0,false) ∈ constant false := List.mem_map_of_mem ((portLaw 0).mpr positive)
    rw [same] at used
    obtain ⟨v,_,pair⟩ := List.mem_map.mp used
    have clash : true = false := congrArg Prod.snd pair
    cases clash
  have atLeast : [constant false,constant true].Nodup := by simp [distinct]
  have atMost : r.2.2.Nodup := by
    rw [observe_accepts_filter found,read.1]
    exact (ProjectedPins.projection_nodup _ _).filter _
  have le := atMost.length_le_of_subset noOther
  have ge := atLeast.length_le_of_subset (show [constant false,constant true] ⊆ r.2.2 from by
    intro p used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact permitted false
    · exact permitted true)
  exact Nat.le_antisymm le ge

theorem raw_phase_cap_declines {n cap : Nat} (positive : 0 < n) (tooFew : cap < 2^n)
    (rank held width : Nat) : Raw.attempt rank cap held width (formula n) = none := by
  obtain ⟨block,site,large⟩ := one_site_has_full_projection n positive
  let out := layout (extracted n)
  let ports := boundary out.2.distinctVars block
  have live : XORSAT.solve (extracted n).1 = true := by
    obtain ⟨a,affine,_⟩ := has_model n
    exact (XORSAT.solve_eq_true_iff _).mpr ⟨a,affine⟩
  have narrow : (extracted n).2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr (fun row hr => decide_eq_true (binary_scaffold n row hr))
  have thin : ProjectedPins.Binary out.2 := by rw [exterior_exact]; exact binary_scaffold n
  have missing : ProjectedPins.run (out.2,cap) ports = none := by
    rw [ProjectedPins.run_exact thin,ProjectedPins.fit]
    change (if (ProjectedPins.projection (layout (extracted n)).2
      (boundary (layout (extracted n)).2.distinctVars block)).length ≤ cap then _ else _) = none
    rw [large,ite_eq_right (Nat.not_le.mpr tooFew)]
  have empty : observeSite rank cap (extracted n) out.2 out.2.distinctVars block = none := by
    rw [observeSite,observe]
    change (ProjectedPins.run (out.2,cap) ports).bind _ = none
    rw [missing,Option.bind_none]
  have member : none ∈ gather rank cap (extracted n) out := by
    rw [←empty,gather]
    exact List.mem_map_of_mem site
  have denied : (gather rank cap (extracted n) out).all Option.isSome = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    exact Bool.false_ne_true (List.all_eq_true.mp pass none member)
  rw [Raw.attempt,decoded,Saturation.attempt,collect,ite_eq_left narrow,ite_eq_left live]
  change (finish out.2 (gather rank cap (extracted n) out)).bind _ = none
  rw [finish,denied,ite_eq_right Bool.false_ne_true,Option.bind_none]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.PhaseBarrier
