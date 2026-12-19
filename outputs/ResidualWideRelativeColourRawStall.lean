import ResidualWideRelativeColourRawLayout
import ResidualWideRelativeObservedColourClosure
import ResidualWideRelativeObservedColourControls

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CNFInput

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph)
open Entry.Exterior (Batch Report)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ScopeAffineSamples (visible)

set_option maxHeartbeats 800000

def visibleNames : Nat ↪ Nat := ⟨visible,fun _ _ => visible_eq⟩

private theorem untag (n : Nat) : visible n / 2 = n := by
  simp [visible]

private theorem word_image (ports : Names) {a : Nat → Bool} {v : Nat} {c : Color}
    {t : ScopeTable} (image : ∀ n,n ∈ ports ↔ n ∈ t.1.map visible)
    (matchColor : ∀ n ∈ t.1,a (visible n) = one v c n) :
    stamp ports a = stampAt visibleNames (ports.map (· / 2)) v c := by
  simp only [stampAt,Clause.relabel,stamp,List.map_map]
  apply List.map_congr_left
  intro n hn
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((image _).mp hn)
  change (visible x,a (visible x)) = (visible (visible x / 2),one v c (visible x / 2))
  rw [untag,matchColor x hx]

private theorem names_untagged {t : ScopeTable} {ports : Names} {v : Nat}
    (image : ∀ n,n ∈ ports ↔ n ∈ t.1.map visible) (shape : SameNames t.1 v) :
    SameNames (ports.map (· / 2)) v := by
  intro n
  constructor
  · intro hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ((image _).mp hx)
    simpa only [untag] using (shape m).mp hm
  · intro hn
    exact List.mem_map.mpr ⟨visible n,(image _).mpr (List.mem_map_of_mem ((shape n).mpr hn)),untag n⟩

attribute [local irreducible] compiled tables in
private theorem raw_publish_for {g : Graph} (good : Frame g) {b : Names} {t : ScopeTable} {i v : Nat}
    (ht : (t,i) ∈ (tables g).zipIdx) (hv : v ∈ g.1) (shape : SameNames t.1 v)
    (words : ∀ w,w ∈ t.2 ↔ ∃ c : Color,w = t.1.map (one v c))
    (site : ∀ n,n ∈ b ↔ n ∈ support t i) {r : Report}
    (wrote : LocalRank.Tables.observeSite 4 8 (compiled g) (LocalRank.layout (compiled g)).2
      (LocalRank.layout (compiled g)).2.distinctVars b = some r) :
    ∃ a : Names,DataAt visibleNames r.2.2 v a := by
  let ext := (LocalRank.layout (compiled g)).2
  let ports := boundary ext.distinctVars b
  change LocalRank.Tables.observe 4 8 ext (LocalRank.piece (compiled g) b) ports = some r at wrote
  have thin := LocalRank.cross_width (compiled_thin g)
  have localThin := LocalRank.piece_width (compiled_thin g) b
  have ready := LocalRank.Tables.observe_ready wrote thin
  have eqPorts := (LocalRank.Tables.observe_data wrote).1
  have image : ∀ n,n ∈ ports ↔ n ∈ t.1.map visible := compiled_ports good hv shape site
  let a : Names := ports.map (· / 2)
  refine ⟨a,names_untagged image shape,fun p => ?_⟩
  constructor
  · intro positive
    have listed := ready.2 positive
    rw [ready.1] at listed
    obtain ⟨u,base,pinEq⟩ := (ProjectedPins.projection_exact thin _ _).mp listed
    change p = stamp r.1 u at pinEq
    have localFit := (LocalRank.Tables.observe_exact wrote thin localThin base).mp (pinEq ▸ positive)
    obtain ⟨c,agree⟩ := (compiled_piece_choices good ht hv shape words site u).mp localFit
    exact ⟨c,pinEq.trans (eqPorts.symm ▸ word_image ports image agree)⟩
  · rintro ⟨c,rfl⟩
    let u (n : Nat) := one v c (n / 2)
    have agree (n : Nat) (_ : n ∈ t.1) : u (visible n) = one v c n := by
      simp only [u,untag]
    have base : ext.eval u = true := by
      change (LocalRank.layout (compiled g)).2.eval u = true
      rw [compiled_layout good,CNF.eval_relabel,show u ∘ visible = one v c from funext fun n => by simp [u,untag]]
      exact (Bool.and_eq_true_iff.mp (by simpa only [binaryPart,CNF.eval_append] using single_binary good v c)).2
    have fits := (compiled_piece_choices good ht hv shape words site u).mpr ⟨c,agree⟩
    have accepted := (LocalRank.Tables.observe_exact wrote thin localThin base).mpr fits
    rwa [eqPorts,word_image ports image agree] at accepted

theorem raw_publish_data {g : Graph} (good : Frame g) {b : Names}
    (hb : b ∈ (LocalRank.layout (compiled g)).1) {r : Report}
    (wrote : LocalRank.Tables.observeSite 4 8 (compiled g) (LocalRank.layout (compiled g)).2
      (LocalRank.layout (compiled g)).2.distinctVars b = some r) :
    ∃ v ∈ g.1,∃ a : Names,DataAt visibleNames r.2.2 v a := by
  obtain ⟨t,i,ht,site⟩ := region_to_table good hb
  obtain ⟨v,hv,shape,words⟩ := table_choices good (List.fst_mem_of_mem_zipIdx ht)
  exact ⟨v,hv,raw_publish_for good ht hv shape words site wrote⟩

attribute [local irreducible] compiled tables in
theorem raw_collected_reports {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) : ReportsAt visibleNames g batch := by
  have narrow := List.all_eq_true.mpr (fun r hr => decide_eq_true (compiled_thin g r hr))
  have live := (XORSAT.solve_eq_true_iff _).mpr (compiled_affine_live good)
  let out := LocalRank.layout (compiled g)
  let writes := LocalRank.Tables.gather 4 8 (compiled g) out
  change (if (compiled g).2.all AffineBinaryAbsorption.binary then
    if XORSAT.solve (compiled g).1 then LocalRank.Tables.finish out.2 writes
    else some ([[]],[]) else none) = some batch at hit
  simp only [show (compiled g).2.all AffineBinaryAbsorption.binary = true from narrow,live,ite_true,
    LocalRank.Tables.finish] at hit
  split at hit
  · rename_i all
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨compiled_layout good,?_,?_⟩
    · intro d hd
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
      obtain ⟨opt,listed,picked⟩ := List.mem_filterMap.mp hr
      obtain ⟨b,hb,wrote⟩ := List.mem_map.mp listed
      exact raw_publish_data good hb (wrote.trans picked)
    · intro v hv
      obtain ⟨t,ht,target⟩ := table_covers good hv
      obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp ht
      have tableAt := List.mk_mem_zipIdx_iff_getElem?.mpr index
      obtain ⟨b,hb,scopes⟩ := region_for_table good tableAt
      have listed : LocalRank.Tables.observeSite 4 8 (compiled g) out.2 out.2.distinctVars b ∈ writes :=
        List.mem_map_of_mem hb
      obtain ⟨r,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ listed)
      have used : r ∈ writes.filterMap id := List.mem_filterMap.mpr ⟨_,listed,wrote⟩
      obtain ⟨w,_,shape,words⟩ := table_choices good ht
      have same := scope_disjoint ((shape _).mp ((target _).mpr (in_scope v 0))) (in_scope v 0)
      subst w
      exact ⟨r.2.2,List.mem_map_of_mem used,raw_publish_for good tableAt hv target words scopes wrote⟩
  · contradiction

theorem raw_entry_stalls {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) :
    CompatibilityClosure.decide batch = none ∧ Helly.decide batch = none :=
  reports_entry_stalls_at good (raw_collected_reports good hit)

theorem raw_closure_fixed {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) :
    CompatibilityClosure.close (PinSummary.ExteriorScope.GuardImplicationTable.build batch.1)
      (domains batch) = domains batch := by
  have rep := raw_collected_reports good hit
  rw [rep.frame]
  exact support_close_fixed_at good rep

theorem raw_board_stalled {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) :
    Palette.Stalled (boardAt visibleNames g batch) :=
  observed_board_stalled_at good (raw_collected_reports good hit)

theorem compiled_batch_colours {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) :
    (∃ a,Entry.Exterior.Model batch a) ↔ ColourApexFold.Colourable g 3 := by
  obtain ⟨_,direct⟩ := observed good
  exact (LocalRank.Tables.collect_spec hit).2.trans ((compile_exact (compile_hit good)).trans
    ((encode_exact g).trans ((LocalRank.Tables.collect_spec direct).2.symm.trans (observed_model_exact good direct))))

theorem raw_sample_stalled (triangle : Bool) :
    ∃ s b,SourceTorso.Context.Affine.compile (encode (Controls.sample triangle)) = some s ∧
      LocalRank.Tables.collect 4 8 s = some b ∧
      CompatibilityClosure.decide b = none ∧ Helly.decide b = none ∧
      ((∃ a,Entry.Exterior.Model b a) ↔ triangle = false) := by
  have good := Controls.sample_frame triangle
  obtain ⟨b,hit⟩ := compiled_collects good
  obtain ⟨first,second⟩ := raw_entry_stalls good hit
  refine ⟨_,b,compile_hit good,hit,first,second,(compiled_batch_colours good hit).trans ?_⟩
  cases triangle
  · simp [Controls.sample_sat]
  · simp [Controls.sample_unsat]

def RawStalled (b : Batch) : Prop :=
  CompilerObserved b ∧ CompatibilityClosure.decide b = none ∧ Helly.decide b = none

theorem observed_raw_stalled (f : CNF Nat) : RawStalled (observedRaw f) := by
  refine ⟨observed_raw_image f,?_⟩
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  exact raw_entry_stalls (attack_graph_frame f) hit

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev T := encPair C (encList (encPair (encList N) (encPair C C)))

theorem raw_stalled_sat_hard : NPHard T {b | RawStalled b ∧ ∃ a,Entry.Exterior.Model b a} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨observedRaw,observed_raw_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (observed_raw_stalled f)).trans (observed_raw_exact f)).symm

theorem P_eq_NP_of_raw_stalled_solver (solve : Batch → Bool) (native : ComputableInPolyTime solve T B)
    (correct : ∀ b,RawStalled b → (solve b = true ↔ ∃ a,Entry.Exterior.Model b a))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ observedRaw,native.comp observed_raw_poly,fun f => ?_⟩
  exact mem_SAT.trans ((correct _ (observed_raw_stalled f)).trans (observed_raw_exact f)).symm

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CNFInput
