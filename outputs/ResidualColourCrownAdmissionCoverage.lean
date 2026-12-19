import ResidualColourCrownAdmissionExact

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open CrownRecovery (active canonical recovered_vertices recovered_adjacency)
open CrownLift (lift code live_form lift_scoped adjacent_code)
open CrownFrame (frame roots stem tip)
open Plan (mem_group output_vertex output_edge)

set_option maxHeartbeats 650000

private abbrev name (u i : Nat) := CrownLift.code (tip (u+2)) i

private theorem lift_tag {g : Graph} {t u i : Nat} (wide : 2 < t) (hu : active g u) (hi : i < t) :
    (Plan.make (lift t (frame g))).tag (name u i) = canonical t g u :=
  (Plan.make_tag _ ((CrownRecovery.tips_form wide).mpr ⟨u,hu,i,hi,rfl⟩)).trans
    (CrownRecovery.layer_representative wide hu hi)

private theorem lift_tagStable {g : Graph} {t : Nat} (wide : 2 < t) {x : Nat}
    (hx : x ∈ (Plan.make (lift t (frame g))).core) :
    let p := Plan.make (lift t (frame g))
    p.tag x ∈ p.core ∧ p.tag (p.tag x) = p.tag x := by
  let p := Plan.make (lift t (frame g))
  obtain ⟨u,hu,i,hi,rfl⟩ := (CrownRecovery.tips_form wide).mp hx
  obtain ⟨j,hj,rep⟩ := CrownRecovery.representative_stays_in_layer wide hu (show 0 < t by omega)
  have same : p.tag (name u i) = name u j := (lift_tag wide hu hi).trans rep
  change p.tag (name u i) ∈ p.core ∧ p.tag (p.tag (name u i)) = p.tag (name u i)
  rw [same]
  exact ⟨(CrownRecovery.tips_form wide).mpr ⟨u,hu,j,hj,rfl⟩,(lift_tag wide hu hj).trans rep⟩

private theorem root_live {g : Graph} {u : Nat} (h : u+2 ∈ roots g) : u ∈ g.1 := by
  rcases List.mem_cons.mp h with eq | h
  · omega
  rcases List.mem_cons.mp h with eq | h
  · omega
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
  exact (show v = u by omega) ▸ hv

private theorem lift_edge_test {g : Graph} {t : Nat} (wide : 2 < t)
    (scopedEdges : PairQuotient.ScopedEdges g) (loopless : ∀ e ∈ g.2,e.1 ≠ e.2)
    {e : Edge} (used : e ∈ (lift t (frame g)).2) : (Plan.make (lift t (frame g))).edgeOK e = true := by
  let p := Plan.make (lift t (frame g))
  obtain ⟨scopeU,scopeV⟩ := lift_scoped (CrownFrame.frame_scoped scopedEdges) t e used
  obtain ⟨a,ha,i,hi,repA⟩ := live_form.mp scopeU
  obtain ⟨b,hb,j,hj,repB⟩ := live_form.mp scopeV
  have near : adjacent (frame g) a b = true := by
    apply ((adjacent_code hi hj).mp ?_).1
    rw [← repA,← repB]
    exact adjacent_iff.mpr (.inl (by simpa using used))
  have leftStem : e.1 ∈ p.stems ↔ ∃ r ∈ roots g,a = stem r := by
    constructor
    · intro seen
      obtain ⟨r,hr,m,_,eq⟩ := (CrownRecovery.stems_form wide).mp seen
      exact ⟨r,hr,(Nat.pair_eq_pair.mp (repA.symm.trans eq)).1⟩
    · rintro ⟨r,hr,rfl⟩
      exact (CrownRecovery.stems_form wide).mpr ⟨r,hr,i,hi,repA⟩
  have rightStem : e.2 ∈ p.stems ↔ ∃ r ∈ roots g,b = stem r := by
    constructor
    · intro seen
      obtain ⟨r,hr,m,_,eq⟩ := (CrownRecovery.stems_form wide).mp seen
      exact ⟨r,hr,(Nat.pair_eq_pair.mp (repB.symm.trans eq)).1⟩
    · rintro ⟨r,hr,rfl⟩
      exact (CrownRecovery.stems_form wide).mpr ⟨r,hr,j,hj,repB⟩
  have notBoth : e.1 ∈ p.stems → e.2 ∈ p.stems → False := by
    intro first second
    obtain ⟨r,_,rfl⟩ := leftStem.mp first
    obtain ⟨s,_,rfl⟩ := rightStem.mp second
    rcases (CrownFrame.stem_adjacent.mp near).2 with eq | eq <;> simp only [stem,tip] at eq <;> omega
  apply Plan.edge_ok_exact.mpr
  by_cases left : e.1 ∈ p.stems
  · exact Or.inr (.inl ⟨left,notBoth left⟩)
  by_cases right : e.2 ∈ p.stems
  · exact Or.inr (.inr ⟨right,left⟩)
  obtain ⟨r,hr,aTip⟩ : ∃ r ∈ roots g,a = tip r := by
    rcases CrownFrame.vertex_form.mp ha with rfl | ⟨r,hr,rfl | rfl⟩
    · exact (right (rightStem.mpr (CrownFrame.center_adjacent.mp near))).elim
    · exact (left (leftStem.mpr ⟨r,hr,rfl⟩)).elim
    · exact ⟨r,hr,rfl⟩
  obtain ⟨s,hs,bTip⟩ : ∃ s ∈ roots g,b = tip s := by
    rcases CrownFrame.vertex_form.mp hb with rfl | ⟨s,hs,rfl | rfl⟩
    · exact (left (leftStem.mpr (CrownFrame.center_adjacent.mp ((adjacent_symm ..).trans near)))).elim
    · exact (right (rightStem.mpr ⟨s,hs,rfl⟩)).elim
    · exact ⟨s,hs,rfl⟩
  rw [aTip,bTip] at near
  obtain ⟨u,v,rfl,rfl,edge⟩ := CrownFrame.tips_adjacent.mp near
  have hu : active g u := ⟨root_live hr,v,root_live hs,edge⟩
  have hv : active g v := ⟨root_live hs,u,root_live hr,(adjacent_symm ..).trans edge⟩
  have apart : u ≠ v := (adjacent_iff.mp edge).elim (fun h => loopless (u,v) h) (fun h => (loopless (v,u) h).symm)
  have eu : e.1 = name u i := repA.trans (congrArg (fun w => CrownLift.code w i) aTip)
  have ev : e.2 = name v j := repB.trans (congrArg (fun w => CrownLift.code w j) bTip)
  exact .inl ⟨(CrownRecovery.tips_form wide).mpr ⟨u,hu,i,hi,eu⟩,
    (CrownRecovery.tips_form wide).mpr ⟨v,hv,j,hj,ev⟩,by
      rw [eu,ev,lift_tag wide hu hi,lift_tag wide hv hj]
      exact fun eq => apart (CrownRecovery.canonical_injective wide hu hv eq)⟩

private theorem lift_stems_single {g : Graph} {t : Nat} (wide : 2 < t)
    {s : Nat} (stemSeen : s ∈ (Plan.make (lift t (frame g))).stems) :
    let p := Plan.make (lift t (frame g))
    ∀ a ∈ p.attachments s,∀ b ∈ p.attachments s,a = b := by
  let p := Plan.make (lift t (frame g))
  obtain ⟨r,hr,i,hi,rfl⟩ := (CrownRecovery.stems_form wide).mp stemSeen
  have attach {result : Nat} (h : result ∈ p.attachments (CrownLift.code (stem r) i)) :
      ∃ u,r = u+2 ∧ result = canonical t g u := by
    obtain ⟨v,left,edge,eq⟩ := Plan.attachment_mem.mp h
    obtain ⟨u,hu,j,hj,rfl⟩ := (CrownRecovery.tips_form wide).mp left
    exact ⟨u,(CrownFrame.stem_tip_adjacent.mp ((adjacent_code hi hj).mp edge).1).1,
      eq.symm.trans (lift_tag wide hu hj)⟩
  change ∀ a ∈ p.attachments (CrownLift.code (stem r) i),∀ b ∈ p.attachments (CrownLift.code (stem r) i),a = b
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := attach ha
  obtain ⟨v,hv,rfl⟩ := attach hb
  have same : u = v := by omega
  rw [same]

private theorem lift_quartet_indices {g : Graph} {t u x : Nat} (wide : 2 < t) (hu : active g u)
    (hx : x ∈ (Plan.make (lift t (frame g))).quartet (canonical t g u)) :
    ∃ i < t,x = name u i := by
  obtain ⟨inCore,fixed⟩ := Plan.quartet_correct hx
  obtain ⟨v,hv,i,hi,rfl⟩ := (CrownRecovery.tips_form wide).mp inCore
  have same := CrownRecovery.canonical_injective wide hv hu ((lift_tag wide hv hi).symm.trans fixed)
  subst v
  exact ⟨i,hi,rfl⟩

private theorem lift_quartet_size {g : Graph} {t : Nat} (wide : 4 ≤ t)
    {r : Nat} (hr : r ∈ (Plan.make (lift t (frame g))).output.1) :
    ((Plan.make (lift t (frame g))).quartet r).length = 4 := by
  let p := Plan.make (lift t (frame g))
  obtain ⟨u,hu,rfl⟩ := (recovered_vertices (by omega)).mp hr
  have nd : ((List.range t).map (name u)).Nodup :=
    List.nodup_range.map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).2)
  have count : t ≤ (p.group (canonical t g u)).length := by
    have le := nd.length_le_of_subset (l₂ := p.group (canonical t g u)) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have bound := List.mem_range.mp hi
      exact mem_group.mpr ⟨(CrownRecovery.tips_form (by omega)).mpr ⟨u,hu,i,bound,rfl⟩,
        lift_tag (by omega) hu bound⟩)
    simpa only [List.length_map,List.length_range] using le
  change ((p.group (canonical t g u)).take 4).length = 4
  rw [List.length_take,Nat.min_eq_left (wide.trans count)]

theorem lift_admitted {g : Graph} {t : Nat} (wide : 4 ≤ t)
    (scopedEdges : PairQuotient.ScopedEdges g) (loopless : ∀ e ∈ g.2,e.1 ≠ e.2) :
    Ready (Plan.make (lift t (frame g))) := by
  let h := lift t (frame g)
  let p := Plan.make h
  refine ⟨fun x hx => lift_tagStable (by omega) hx,
    fun _ used => lift_edge_test (by omega) scopedEdges loopless used,
    fun _ seen => lift_stems_single (by omega) seen,
    fun _ seen => lift_quartet_size wide seen,?_⟩
  intro e he
  have link : adjacent (CrownRecovery.compress h) e.1 e.2 = true := adjacent_iff.mpr (.inl he)
  obtain ⟨u,v,hu,hv,left,right,base⟩ := (recovered_adjacency (by omega)).mp link
  have leftLive : e.1 ∈ p.output.1 := (recovered_vertices (by omega)).mpr ⟨u,hu,left⟩
  have rightLive : e.2 ∈ p.output.1 := (recovered_vertices (by omega)).mpr ⟨v,hv,right⟩
  rw [pick_from_book leftLive,pick_from_book rightLive,left,right]
  apply crossing_ok_exact.mpr
  intro a ha b hb different
  obtain ⟨i,hi,rfl⟩ := lift_quartet_indices (by omega) hu ha
  obtain ⟨j,hj,rfl⟩ := lift_quartet_indices (by omega) hu hb
  have apart : i ≠ j := fun eq => different (congrArg (name u) eq)
  have compatible : adjacent (frame g) (tip (u+2)) (tip (v+2)) = true :=
    CrownFrame.tips_adjacent.mpr ⟨u,v,rfl,rfl,base⟩
  have empty : misses h (name u i) (name u j) (p.quartet (canonical t g v)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨seen,miss⟩ := List.mem_filter.mp hx
    obtain ⟨k,hk,rfl⟩ := lift_quartet_indices (by omega) hv seen
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp miss
    by_cases ik : i = k
    · have jk : j ≠ k := fun other => apart (ik.trans other.symm)
      have yes := (adjacent_code hj hk).mpr ⟨compatible,jk⟩
      simp [h,yes] at r
    · have yes := (adjacent_code hi hk).mpr ⟨compatible,ik⟩
      simp [h,yes] at l
  change (misses h (name u i) (name u j) (p.quartet (canonical t g v))).length ≤ 1
  rw [empty]
  decide

theorem prepare_identity {g : Graph} (unique : g.1.Nodup) (scopedEdges : PairQuotient.ScopedEdges g) :
    CutFactor.prepare g = g := by
  unfold CutFactor.prepare
  rw [unique.dedup]
  apply Prod.ext
  · rfl
  · change g.2.filter (fun e => g.1.contains e.1 && g.1.contains e.2) = g.2
    exact List.filter_eq_self.mpr (fun e he => by
      obtain ⟨left,right⟩ := scopedEdges e he
      simp [left,right])

end CanonicalResidual.ColourApexFold.CrownAdmission

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier

open Cslib.Logic.PL
open ColourApexFold.CrownAdmission

theorem hard_graph_admitted (k : Nat) (f : CNF Nat) : Ready (Plan.make (hardGraph k f)) :=
  lift_admitted (t := k+5) (by omega) (ColourApexFold.SquareParityPadding.fromStandard_scoped _)
    (ColourApexFold.SquareParityPadding.fromStandard_loopless _)

theorem hard_graph_shrinks (k : Nat) (f : CNF Nat) :
    tryShrink (hardGraph k f) = some (ColourApexFold.CrownRecovery.compress (hardGraph k f)) := by
  let g := hardGraph k f
  have good : Frame g := hard_graph_frame k f
  have normal := prepare_identity good.vertices_unique good.edges_scoped
  have admit := (ColourApexFold.CrownAdmission.check_exact (Plan.make g)).mpr (hard_graph_admitted k f)
  have benefit : (ColourApexFold.CrownRecovery.compress g).1.length < g.1.length := by
    have multiplied : (k+5) * (ColourApexFold.CrownRecovery.compress g).1.length ≤ g.1.length :=
      recovered_hard_shrink k f
    have twice := (Nat.mul_le_mul_right _ (show 2 ≤ k+5 by omega)).trans multiplied
    have nonzero := List.length_pos_iff.mpr good.nonempty
    omega
  change tryShrink g = some (ColourApexFold.CrownRecovery.compress g)
  unfold tryShrink
  rw [normal]
  change (if (ColourApexFold.CrownAdmission.check (Plan.make g).prepare &&
    Decidable.decide ((ColourApexFold.CrownRecovery.compress g).1.length < g.1.length)) then
      some (ColourApexFold.CrownRecovery.compress g) else none) = _
  simp [admit,benefit]

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier
