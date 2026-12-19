import ResidualAffineCoverProjectedTriangleSharedSplit
import ResidualAffineCoverProjectedTriangleSplitControls

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedSplit.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 4000
set_option maxHeartbeats 950000

open SplitCover.Controls (network copy bridge name full)

private theorem network_one_polarity (ps : List SharedPhases.Phase) (n : Nat) :
    ∀ r ∈ network ps n,(0,false) ∉ r := by
  intro r hr hit
  obtain ⟨i,_,part⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp part with rfl | inCopy
  · simp [bridge,name] at hit
  · obtain ⟨old,_,rfl⟩ := List.mem_map.mp inCopy
    obtain ⟨l,_,same⟩ := List.mem_map.mp hit
    have impossible : name i l.1 = 0 := congrArg Prod.fst same
    unfold name at impossible
    omega

theorem shared_network_total (ps : List SharedPhases.Phase) (n : Nat) :
    ∃ b,trial (network ps n) 0 = some b := by
  apply trial_total (fun r hr => ((SplitCover.Controls.network_shape ps n).1.1 r hr).1.le)
  rw [layout_eq_low (network_one_polarity ps n)]
  exact SplitCover.Controls.network_cofactor_cover ps n false

theorem shared_network_refutes : trial full 0 = some false := by
  obtain ⟨b,h⟩ := shared_network_total SharedPhases.allPhases 3
  have eq : b = false := Bool.eq_false_iff.mpr (fun yes =>
    SplitCover.Controls.full_unsat ((trial_exact h).mp yes))
  exact eq ▸ h

theorem shared_network_accepts (p : SharedPhases.Phase) (n : Nat) (pos : 0 < n) :
    trial (network (SharedPhases.allPhases.filter (· != p)) n) 0 = some true := by
  obtain ⟨b,h⟩ := shared_network_total (SharedPhases.allPhases.filter (· != p)) n
  have yes := (SharedPhases.family_sat_iff (SharedPhases.allPhases.filter (· != p))).mpr ⟨p,by simp⟩
  have sat := (SplitCover.Controls.network_sat pos).mpr yes
  exact (trial_exact h).mpr sat ▸ h

private def triple (i : Fin 6) : Clause Nat :=
  [(3 * i.val + 1,true),(3 * i.val + 2,true),(3 * i.val + 3,true)]

private def body : CNF Nat :=
  [triple 0,triple 1,triple 2,triple 3,triple 4,triple 5,
    [(1,true),(4,true)],[(7,true),(10,true)],[(13,true),(16,true)]]

def switched : CNF Nat := body ++
  [[(0,true),(1,false),(7,false)],[(0,false),(7,false),(13,false)]]

private def loLink : Clause Nat := [(1,false),(7,false)]
private def hiLink : Clause Nat := [(7,false),(13,false)]

private def switchedLayout : CNF Nat := body ++ [loLink,hiLink]

private theorem switched_layout_eq : layout switched 0 = switchedLayout := rfl

private theorem switched_cofactor (bit : Bool) :
    switched.restrict 0 bit = body ++ [if bit then hiLink else loLink] := by cases bit <;> rfl

private def owner (bit : Bool) (v : Nat) : Bool :=
  if bit then v ≤ 6 else 13 ≤ v

private def branchKeys (bit group : Bool) : Names :=
  if bit then (if group then [1,4] else [7,10,13,16])
  else (if group then [13,16] else [1,4,7,10])

theorem switched_cover (b : Bool) : SplitCover.CoveredParts (switched.restrict 0 b) := by
  apply SplitCover.covered_of_owners (owner b) (branchKeys b)
  · intro i
    cases b <;> cases i <;> decide
  · rw [switched_cofactor]
    cases b <;> decide +kernel
  · rw [switched_cofactor]
    cases b <;> decide +kernel

private theorem switched_width : ∀ r ∈ switched,r.length ≤ 3 := by
  decide +kernel

theorem separate_accepts : SplitCover.trial switched 0 = some true := by
  obtain ⟨b,got⟩ := SplitCover.trial_total switched_width (switched_cover false) (switched_cover true)
  have live : switched.Satisfiable :=
    ⟨fun v => v != 1 && v != 7 && v != 13, by decide +kernel⟩
  exact (SplitCover.trial_exact got).mpr live ▸ got

private theorem layout_reaches {v : Nat} (active : v ∈ switchedLayout.distinctVars) :
    v ∈ Component.zone switchedLayout (Component.links switchedLayout) 1 := by
  let z := Component.zone switchedLayout (Component.links switchedLayout) 1
  have root : 1 ∈ switchedLayout.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨triple 0,by decide,true,List.mem_cons_self⟩)
  have one : 1 ∈ z := Component.zone_seed root
  have step {r : Clause Nat} (used : r ∈ switchedLayout) {l m : Literal Nat}
      (entry : l ∈ r) (into : m ∈ r) (known : l.1 ∈ z) : m.1 ∈ z :=
    Component.zone_holds_row used entry into known
  have four : 4 ∈ z := step (r := [(1,true),(4,true)]) (by decide)
    (l := (1,true)) (m := (4,true)) (by decide) (by decide) one
  have seven : 7 ∈ z := step (r := loLink) (by decide)
    (l := (1,false)) (m := (7,false)) (by decide) (by decide) one
  have ten : 10 ∈ z := step (r := [(7,true),(10,true)]) (by decide)
    (l := (7,true)) (m := (10,true)) (by decide) (by decide) seven
  have thirteen : 13 ∈ z := step (r := hiLink) (by decide)
    (l := (7,false)) (m := (13,false)) (by decide) (by decide) seven
  have sixteen : 16 ∈ z := step (r := [(13,true),(16,true)]) (by decide)
    (l := (13,true)) (m := (16,true)) (by decide) (by decide) thirteen
  obtain ⟨r,hr,b,inRow⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp active)
  have rootSeen : ∃ p ∈ r,p.1 ∈ z := by
    simp only [switchedLayout,body,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨(1,true),h.symm ▸ List.mem_cons_self,one⟩
    · exact ⟨(4,true),h.symm ▸ List.mem_cons_self,four⟩
    · exact ⟨(7,true),h.symm ▸ List.mem_cons_self,seven⟩
    · exact ⟨(10,true),h.symm ▸ List.mem_cons_self,ten⟩
    · exact ⟨(13,true),h.symm ▸ List.mem_cons_self,thirteen⟩
    · exact ⟨(16,true),h.symm ▸ List.mem_cons_self,sixteen⟩
    · exact ⟨(1,true),h.symm ▸ List.mem_cons_self,one⟩
    · exact ⟨(7,true),h.symm ▸ List.mem_cons_self,seven⟩
    · exact ⟨(13,true),h.symm ▸ List.mem_cons_self,thirteen⟩
    · exact ⟨(1,false),h.symm ▸ List.mem_cons_self,one⟩
    · exact ⟨(7,false),h.symm ▸ List.mem_cons_self,seven⟩
  obtain ⟨l,hl,hz⟩ := rootSeen
  exact step hr hl inRow hz

private theorem piece_eq {p : HullSplit.Piece} (used : p ∈ HullSplit.pieces switchedLayout) :
    p.2 = switchedLayout := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  have same := Component.zone_eq_on_overlap (Component.zone_seed hu) (layout_reaches hu)
  rw [same]
  apply List.filter_eq_self.mpr
  intro r hr
  have nonempty : r ≠ [] := fun same => (by decide : [] ∉ switchedLayout) (same ▸ hr)
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r nonempty
  have active := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (layout_reaches active)⟩

theorem common_cover_lower {xs : Names}
    (covers : SourceBackdoor.Cover (SourceBackdoor.supports (layout switched 0)) xs) : 6 ≤ xs.length := by
  classical
  have found (i : Fin 6) : ∃ v ∈ (triple i).map Prod.fst,v ∈ xs := by
    apply covers
    exact SourceBackdoor.supports_mem.mpr ⟨triple i,by rw [switched_layout_eq]; fin_cases i <;> decide,rfl,rfl⟩
  have interval (i : Fin 6) {v : Nat} (hit : v ∈ (triple i).map Prod.fst) :
      3*i.val + 1 ≤ v ∧ v ≤ 3*i.val + 3 := by
    simp only [triple,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with h | h | h <;> omega
  have separate (i j : Fin 6) (ne : i ≠ j) :
      List.Disjoint ((triple i).map Prod.fst) ((triple j).map Prod.fst) := by
    intro v inI inJ
    exact ne (Fin.ext (by have hi := interval i inI; have hj := interval j inJ; omega))
  let chosen (i : Fin 6) := Classical.choose (found i)
  have inj : Function.Injective chosen := by
    intro i j same
    by_contra ne
    have li := (Classical.choose_spec (found i)).1
    have lj := (Classical.choose_spec (found j)).1
    change chosen i ∈ (triple i).map Prod.fst at li
    change chosen j ∈ (triple j).map Prod.fst at lj
    exact separate i j ne li (same.symm ▸ lj)
  have sub : Finset.univ.image chosen ⊆ xs.toFinset := by
    intro v used
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
    exact List.mem_toFinset.mpr (Classical.choose_spec (found i)).2
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at card
  exact card.trans (List.toFinset_card_le _)

private theorem refuses {p : HullSplit.Piece} (used : p ∈ HullSplit.pieces (layout switched 0)) :
    (memo p).2 = none := by
  have whole := piece_eq (switched_layout_eq ▸ used)
  have echo : p.2 = layout switched 0 := whole.trans switched_layout_eq.symm
  change SplitCover.choose p.2 = none
  rw [echo]
  apply (SourceBackdoor.search_none_iff ..).mpr
  rintro ⟨xs,cover,cap⟩
  have wide := common_cover_lower cover
  omega

private theorem one_piece : ∃ p,p ∈ HullSplit.pieces (layout switched 0) := by
  rw [switched_layout_eq]
  have root : 1 ∈ switchedLayout.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨triple 0,by decide,true,List.mem_cons_self⟩)
  exact ⟨_,List.mem_map_of_mem (Component.zone_in_zones root)⟩

private theorem no_planned_reply {g space : CNF Nat} (noEmpty : [] ∉ g)
    (nonempty : ∃ p,p ∈ HullSplit.pieces space)
    (missing : ∀ p ∈ HullSplit.pieces space,(memo p).2 = none) :
    phase g ((HullSplit.pieces space).map fun p =>
      (memo p).2.map (SplitCover.phases (TwoTerminal.localRows g p.1))) = none := by
  have allNone (p : HullSplit.Piece) (hp : p ∈ HullSplit.pieces space) :
      (memo p).2.map (SplitCover.phases (TwoTerminal.localRows g p.1)) = none := by
    rw [missing p hp]
    rfl
  unfold phase
  rw [ite_eq_right (by simpa using noEmpty)]
  unfold HullSplit.meet
  split
  · rename_i seen
    obtain ⟨p,hp,denied⟩ := List.mem_map.mp (List.contains_iff_mem.mp seen)
    rw [allNone p hp] at denied
    contradiction
  · split
    · rename_i yes
      obtain ⟨p,hp⟩ := nonempty
      have checked := List.all_eq_true.mp yes _ (List.mem_map_of_mem hp)
      rw [allNone p hp] at checked
      contradiction
    · rfl

private theorem no_split_reply {f : CNF Nat} {v : Nat} (width : SourceBackdoor.narrow f = true)
    (noEmpty : ∀ b : Bool, [] ∉ f.restrict v b)
    (nonempty : ∃ p,p ∈ HullSplit.pieces (layout f v))
    (missing : ∀ p ∈ HullSplit.pieces (layout f v),(memo p).2 = none) :
    trial f v = none := by
  let tab := phasePair (cofactors (f,v)) ((prepare f v).map (reply (cofactors (f,v))))
  have known (b : Bool) : pick tab b = none := by
    rw [show tab = _ from rfl,phase_pair]
    exact no_planned_reply (noEmpty b) nonempty missing
  have lo : tab.1 = none := known false
  have hi : tab.2 = none := known true
  rw [trial,ite_eq_left width,show assess (collectInput (f,v)) = HullSplit.joinBits tab.1 tab.2 from rfl,lo,hi]
  rfl

theorem shared_switch_abstains : trial switched 0 = none := by
  apply no_split_reply ((SourceBackdoor.narrow_iff switched).mpr switched_width)
    (fun b => ?_) one_piece (fun _ => refuses)
  rw [switched_cofactor]
  cases b <;> decide

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SharedSplit.Controls
