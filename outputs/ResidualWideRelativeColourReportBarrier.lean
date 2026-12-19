import ResidualWideRelativeColourRawStall
import ResidualWideRelativeContextElimination
import BinaryCoreBarrier

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open Entry.Exterior (Batch Report Ready)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)

set_option maxHeartbeats 850000

def ReportProjection (batch : Batch) (r : Report) (a : Nat → Bool) : Prop :=
  ∃ w : Nat → Bool, batch.1.eval w = true ∧ stamp r.1 w ∈ r.2.2 ∧
    ∀ n ∉ r.1, w n = a n

private theorem stamp_names (b : Names) (a : Nat → Bool) : (stamp b a).map Prod.fst = b := by
  simp [stamp,List.map_map,Function.comp_def]

theorem report_scope {code : Nat ↪ Nat} {batch : Batch} {r : Report} {v : Nat} {b : Names}
    (ready : Ready batch) (hr : r ∈ batch.2) (shape : DataAt code r.2.2 v b) : r.1 = b.map code := by
  obtain ⟨scopeProjection,positive⟩ := ready.2 r hr
  have hit := (scopeProjection _).mp (positive (data_at_row shape 0))
  obtain ⟨a,_,eq⟩ := (ProjectedPins.projection_exact ready.1 r.1 _).mp hit
  have same := congrArg (List.map Prod.fst) eq
  change _ = (stamp r.1 a).map Prod.fst at same
  rw [stamp_names] at same
  simpa [stampAt,stamp,Clause.relabel,List.map_map,Function.comp_def] using same.symm

private theorem key_in_report {code : Nat ↪ Nat} {r : Report} {b : Names} {v u : Nat} {c : Color}
    (scopeEq : r.1 = b.map code) (shape : SameNames b v) : code (key u c) ∈ r.1 ↔ u = v := by
  rw [scopeEq]
  constructor
  · intro hit
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp hit
    have yes : key u c ∈ scope v := code.injective eq ▸ (shape _).mp hn
    exact scope_disjoint (in_scope u c) yes
  · intro equal
    subst u
    exact List.mem_map_of_mem ((shape _).mpr (in_scope v c))

private theorem stamp_at_read {code : Nat ↪ Nat} {ns b : Names} {a : Nat → Bool}
    {v : Nat} {c : Color} (eq : stamp ns a = stampAt code b v c) (n : Nat) (hn : n ∈ b) :
    a (code n) = one v c n := by
  have used : (code n,one v c n) ∈ stamp ns a := eq.symm ▸
    (List.mem_map_of_mem (f := Prod.map code id) (List.mem_map_of_mem hn))
  obtain ⟨m,_,same⟩ := List.mem_map.mp used
  change (m,a m) = (code n,one v c n) at same
  have h : m = code n := congrArg Prod.fst same
  subst m
  exact congrArg Prod.snd same

private theorem tagged_clause (code : Nat ↪ Nat) (e : Edge) (c : Color) (a : Nat → Bool) :
    (Clause.relabel code (forbid e c)).eval a = true ↔
      a (code (key e.1 c)) = false ∨ a (code (key e.2 c)) = false := by
  simp [forbid,mutexRow,Clause.relabel,Clause.eval_cons,Literal.eval]

private theorem tagged_touch {code : Nat ↪ Nat} {r : Report} {b : Names} {v : Nat}
    (scopeEq : r.1 = b.map code) (shape : SameNames b v) (e : Edge) (c : Color) :
    ReportElimination.touches r.1 (Clause.relabel code (forbid e c)) = true ↔ e.1 = v ∨ e.2 = v := by
  simp [ReportElimination.touches,forbid,mutexRow,Clause.relabel,key_in_report scopeEq shape]

private theorem outside_of_model {batch : Batch} {r : Report} {a w : Nat → Bool}
    (model : batch.1.eval w = true) (same : ∀ n ∉ r.1,w n = a n) :
    (ReportElimination.outside r.1 batch.1).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro clause seen
  obtain ⟨prior,no⟩ := List.mem_filter.mp seen
  obtain ⟨l,hl,sat⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model clause prior)
  have off : l.1 ∉ r.1 := by
    intro h
    have yes : ReportElimination.touches r.1 clause = true :=
      List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr h⟩
    simp [yes] at no
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(same _ off).symm.trans sat⟩

def AvailableColor (code : Nat ↪ Nat) (g : Graph) (v : Nat) (a : Nat → Bool) (c : Color) : Prop :=
  ∀ w, adjacent g v w = true → a (code (key w c)) = false

theorem report_projection_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    {v : Nat} {b : Names} (good : Frame g) (frame : batch.1 = (exterior g).relabel code)
    (scopeEq : r.1 = b.map code) (shape : DataAt code r.2.2 v b) (a : Nat → Bool) :
    ReportProjection batch r a ↔
      (ReportElimination.outside r.1 batch.1).eval a = true ∧ ∃ c,AvailableColor code g v a c := by
  constructor
  · rintro ⟨w,model,accepted,same⟩
    obtain ⟨c,pins⟩ := (shape.2 _).mp accepted
    have on : w (code (key v c)) = true := by
      simpa [one] using stamp_at_read pins _ ((shape.1 _).mpr (in_scope v c))
    refine ⟨outside_of_model model same,c,fun u linked => ?_⟩
    have neq : u ≠ v := by
      intro eq
      subst u
      rcases (adjacent_iff ..).mp linked with edge | edge <;> exact good.loopless _ edge rfl
    have off : code (key u c) ∉ r.1 := fun h => neq ((key_in_report scopeEq shape.1).mp h)
    have forEdge (e : Edge) (he : e ∈ g.2) := tagged_clause code e c w |>.mp
      ((CNF.eval_eq_true_iff ..).mp model _ (by rw [frame]; exact List.mem_map_of_mem (outside_used he c)))
    rw [← same _ off]
    rcases (adjacent_iff ..).mp linked with edge | edge
    · exact (forEdge (v,u) edge).resolve_left (by simp [on])
    · exact (forEdge (u,v) edge).resolve_right (by simp [on])
  · rintro ⟨outside,c,avail⟩
    classical
    let w (n : Nat) : Bool := if n ∈ r.1 then n == code (key v c) else a n
    have same (n : Nat) (hn : n ∉ r.1) : w n = a n := by simp [w,hn]
    have inScope (d : Color) : w (code (key v d)) = (d == c) := by
      have yes : code (key v d) ∈ r.1 := (key_in_report scopeEq shape.1).mpr rfl
      rw [show w (code (key v d)) = (code (key v d) == code (key v c)) by simp [w,yes]]
      apply Bool.eq_iff_iff.mpr
      simp [code.injective.eq_iff,key_eq]
    have outsideScope (u : Nat) (d : Color) (off : u ≠ v) : w (code (key u d)) = a (code (key u d)) :=
      same _ (fun h => off ((key_in_report scopeEq shape.1).mp h))
    refine ⟨w,?_,?_,same⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro row used
      rw [frame] at used
      obtain ⟨base,hbase,rfl⟩ := List.mem_map.mp used
      obtain ⟨e,edge,d,rfl⟩ := outside_data hbase
      apply (tagged_clause code e d w).mpr
      by_cases first : e.1 = v
      · have other : e.2 ≠ v := fun h => good.loopless e edge (first.trans h.symm)
        by_cases color : d = c
        · subst d
          exact Or.inr ((outsideScope _ _ other).trans (avail _ ((adjacent_iff ..).mpr
            (Or.inl (show (v,e.2) ∈ g.2 by simpa only [← first] using edge)))))
        · exact Or.inl (by simp [first,inScope,color])
      · by_cases second : e.2 = v
        · by_cases color : d = c
          · subst d
            exact Or.inl ((outsideScope _ _ first).trans (avail _ ((adjacent_iff ..).mpr
              (Or.inr (show (e.1,v) ∈ g.2 by simpa only [← second] using edge)))))
          · exact Or.inr (by simp [second,inScope,color])
        · have rowIn : Clause.relabel code (forbid e d) ∈ batch.1 := by
            rw [frame]
            exact List.mem_map_of_mem hbase
          have off : ReportElimination.touches r.1 (Clause.relabel code (forbid e d)) = false :=
            Bool.eq_false_iff.mpr (fun h => (tagged_touch scopeEq shape.1 e d).mp h |>.elim first second)
          have holds := (CNF.eval_eq_true_iff ..).mp outside _ (List.mem_filter.mpr ⟨rowIn,by simp [off]⟩)
          rw [outsideScope _ _ first,outsideScope _ _ second]
          exact (tagged_clause code e d a).mp holds
    · have pins : stamp r.1 w = stampAt code b v c := by
        rw [scopeEq]
        simp only [stampAt,stamp,Clause.relabel,List.map_map]
        apply List.map_congr_left
        intro n hn
        obtain ⟨d,rfl⟩ := scope_mem.mp ((shape.1 _).mp hn)
        change (code (key v d),w (code (key v d))) = (code (key v d),one v c (key v d))
        simp [inScope,one,key_eq]
      exact pins.symm ▸ data_at_row shape c

private def onNeighbor (code : Nat ↪ Nat) (u : Nat) (enabled : Color → Bool) (n : Nat) : Bool :=
  (List.finRange 3).any fun c => (n == code (key u c)) && enabled c

private theorem neighbor_bits (code : Nat ↪ Nat) (u v : Nat) (enabled : Color → Bool) (c : Color) :
    onNeighbor code u enabled (code (key v c)) = true ↔ v = u ∧ enabled c = true := by
  simp only [onNeighbor,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,code.injective.eq_iff,key_eq]
  constructor
  · rintro ⟨d,_,⟨eq,rfl⟩,yes⟩
    exact ⟨eq,yes⟩
  · rintro ⟨rfl,yes⟩
    exact ⟨c,List.mem_finRange _,⟨rfl,rfl⟩,yes⟩

private theorem neighbor_model {code : Nat ↪ Nat} {g : Graph} (good : Frame g) (u : Nat)
    (enabled : Color → Bool) : ((exterior g).relabel code).eval (onNeighbor code u enabled) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨base,hbase,rfl⟩ := List.mem_map.mp hr
  obtain ⟨e,edge,c,rfl⟩ := outside_data hbase
  apply (tagged_clause code e c _).mpr
  by_cases left : onNeighbor code u enabled (code (key e.1 c)) = true
  · exact Or.inr (Bool.eq_false_iff.mpr fun right => good.loopless e edge
      (((neighbor_bits ..).mp left).1.trans ((neighbor_bits ..).mp right).1.symm))
  · exact Or.inl (Bool.eq_false_iff.mpr left)

theorem projection_not_majority {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    {v u : Nat} {b : Names} (good : Frame g) (frame : batch.1 = (exterior g).relabel code)
    (scopeEq : r.1 = b.map code) (shape : DataAt code r.2.2 v b) (linked : adjacent g v u = true) :
    ¬ BoundaryStates.MajorityClosed (ReportProjection batch r) := by
  let witness (c : Color) := onNeighbor code u (fun d => d != c)
  have exact_ := report_projection_exact good frame scopeEq shape
  have yes (c : Color) : ReportProjection batch r (witness c) := by
    have base : batch.1.eval (witness c) = true := frame.symm ▸ neighbor_model good u _
    refine (exact_ _).mpr ⟨outside_of_model base (fun _ _ => rfl),c,fun w _ => ?_⟩
    exact Bool.eq_false_iff.mpr (fun h => by simpa using ((neighbor_bits ..).mp h).2)
  intro closed
  obtain ⟨_,c,avail⟩ := (exact_ _).mp (closed (witness 0) (witness 1) (witness 2) (yes 0) (yes 1) (yes 2))
  have read (d : Color) : witness d (code (key u c)) = (c != d) :=
    Bool.eq_iff_iff.mpr ((neighbor_bits ..).trans (by simp))
  have no := avail u linked
  change BoundaryStates.majority (witness 0 _) (witness 1 _) (witness 2 _) = false at no
  simp only [read,BoundaryStates.majority] at no
  fin_cases c <;> exact Bool.noConfusion no

theorem no_binary_report_projection {batch : Batch} {r : Report}
    (failure : ¬ BoundaryStates.MajorityClosed (ReportProjection batch r)) :
    ¬ ∃ f : CNF Nat,ProjectedPins.Binary f ∧ ∀ a, f.eval a = true ↔ ReportProjection batch r a := by
  rintro ⟨f,thin,exact_⟩
  apply failure
  intro a b c ha hb hc
  exact (exact_ _).mp (BinaryCoreSummary.widthTwo_majority f thin _ _ _
    ((exact_ _).mpr ha) ((exact_ _).mpr hb) ((exact_ _).mpr hc))

theorem no_binary_with_private_names {batch : Batch} {r : Report} (hidden : Set Nat)
    (failure : ¬ BoundaryStates.MajorityClosed (ReportProjection batch r)) :
    ¬ ∃ f : CNF Nat,ProjectedPins.Binary f ∧ ∀ a,
      (∃ w : Nat → Bool,f.eval w = true ∧ (∀ n ∉ hidden,w n = a n)) ↔ ReportProjection batch r a := by
  rintro ⟨f,thin,exact_⟩
  apply failure
  intro a b c ha hb hc
  obtain ⟨x,hx,ax⟩ := (exact_ a).mpr ha
  obtain ⟨y,hy,by_⟩ := (exact_ b).mpr hb
  obtain ⟨z,hz,cz⟩ := (exact_ c).mpr hc
  refine (exact_ _).mp ⟨_,BinaryCoreSummary.widthTwo_majority f thin x y z hx hy hz,?_⟩
  intro n hn
  simp only [ax n hn,by_ n hn,cz n hn]

theorem report_eliminators_stop {batch : Batch} {r : Report} (ready : Ready batch) (hr : r ∈ batch.2)
    (failure : ¬ BoundaryStates.MajorityClosed (ReportProjection batch r)) :
    ContextElimination.eliminate batch r = none ∧
      (∀ cap,ContextElimination.eliminateCapped cap batch r = none) ∧
      ReportElimination.eliminate batch r = none := by
  have obstruction := no_binary_report_projection failure
  refine ⟨?_,fun cap => ?_,?_⟩
  · cases result : ContextElimination.eliminate batch r with
    | none => rfl
    | some _ => exact (obstruction (ContextElimination.eliminate_binary_projection ready hr result)).elim
  · cases result : ContextElimination.eliminateCapped cap batch r with
    | none => rfl
    | some _ => exact (obstruction (ContextElimination.eliminate_capped_binary_projection ready hr result)).elim
  · cases result : ReportElimination.eliminate batch r with
    | none => rfl
    | some _ =>
      unfold ReportElimination.eliminate at result
      split at result
      · obtain ⟨es,routed,reply⟩ := Option.bind_eq_some_iff.mp result
        obtain ⟨g,done,_⟩ := Option.map_eq_some_iff.mp reply
        have thin : ProjectedPins.Binary (ReportElimination.outside r.1 batch.1) :=
          fun c hc => ready.1 c (List.mem_filter.mp hc).1
        have width := (PositiveBoundary.compile_exact done).1
        exact (obstruction ⟨ReportElimination.outside r.1 batch.1 ++ g,
          fun c hc => (List.mem_append.mp hc).elim (thin c) (width c),
          fun a => ReportElimination.projected_exact ready hr routed done a⟩).elim
      · contradiction

theorem every_report_projection_fails {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) {r : Report}
    (hr : r ∈ batch.2) : ¬ BoundaryStates.MajorityClosed (ReportProjection batch r) := by
  have inReports : r.2.2 ∈ domains batch := List.mem_map_of_mem hr
  obtain ⟨v,hv,b,shape⟩ := reports.every _ inReports
  obtain ⟨u,_,_,_,_,_,_,_,_,linked,_,_⟩ := good.neighbors v hv
  exact projection_not_majority good reports.frame (report_scope ready hr shape) shape linked

theorem report_scans_stop {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (rankCap rowCap : Nat) :
    ContextElimination.scan rankCap batch = none ∧ ContextElimination.scanCapped rowCap rankCap batch = none ∧
      ReportElimination.scan rankCap batch = none := by
  have stopped (r : Report) (hr : r ∈ batch.2) :=
    report_eliminators_stop ready hr (every_report_projection_fails good ready reports hr)
  refine ⟨?_,?_,?_⟩
  · apply List.findSome?_eq_none_iff.mpr
    intro r hr
    simp only [ContextElimination.tryReport,(stopped r hr).1,Option.bind_none]
  · apply List.findSome?_eq_none_iff.mpr
    intro r hr
    simp only [ContextElimination.tryCapped,(stopped r hr).2.1 rowCap,Option.bind_none]
  · apply List.findSome?_eq_none_iff.mpr
    intro r hr
    simp only [ReportElimination.tryReport,(stopped r hr).2.2,Option.bind_none]

theorem signed_extract_binary {base : CNF Nat} (thin : ProjectedPins.Binary base) (ns : Names) :
    ∃ es, ReportElimination.signedExtract ns base = some es := by
  let entries := (base.filter fun c => ReportElimination.touches ns c && ReportElimination.leaves ns c).map
    (ReportElimination.signedDirected ns)
  have done : entries.all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨inBase,both⟩ := List.mem_filter.mp hr
    have width := thin r inBase
    rcases r with _ | ⟨l,_ | ⟨q,_ | ⟨p,tail⟩⟩⟩
    · simp [ReportElimination.touches] at both
    · simp [ReportElimination.touches,ReportElimination.leaves] at both
    · by_cases left : l.1 ∈ ns <;> by_cases right : q.1 ∈ ns <;>
        simp [ReportElimination.touches,ReportElimination.leaves,left,right] at both <;>
        simp [ReportElimination.signedDirected,left,right]
    · simp at width
  exact ⟨entries.filterMap id,show (if entries.all Option.isSome then some (entries.filterMap id) else none) =
    some (entries.filterMap id) by simp only [done,ite_true]⟩

private theorem observe_positive_nodup {k cap : Nat} {base : CNF Nat} {s : LocalRank.Mixed}
    {ports : Names} {r : Report} (thin : ProjectedPins.Binary base)
    (wrote : LocalRank.Tables.observe k cap base s ports = some r) : r.2.2.Nodup := by
  obtain ⟨_,listed,_,eq⟩ := LocalRank.Tables.observe_data wrote
  rw [eq,(ProjectedPins.run_some thin listed).1]
  simp only [LocalRank.positives,LocalRank.replies,List.filter_map,List.map_map,Function.comp_def,List.map_id_fun',id_eq]
  exact (ProjectedPins.projection_nodup _ _).filter _

private theorem stamps_distinct {code : Nat ↪ Nat} {b : Names} {v : Nat} (shape : SameNames b v) :
    Function.Injective (stampAt code b v) := by
  intro c d same
  have present : key v c ∈ b := (shape _).mpr (in_scope v c)
  have pin : (code (key v c),true) ∈ stampAt code b v c := List.mem_map.mpr
    ⟨(key v c,true),List.mem_map.mpr ⟨key v c,present,by simp [one]⟩,rfl⟩
  rw [same] at pin
  unfold stampAt Clause.relabel at pin
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp pin
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hl
  have first : n = key v c := code.injective (congrArg Prod.fst eq)
  subst n
  have positive : one v d (key v c) = true := congrArg Prod.snd eq
  simpa [one,key_eq] using positive

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary boundary_mem region_agree)

attribute [local irreducible] compiled tables in
private theorem raw_report_observed {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) {r : Report} (hr : r ∈ batch.2) :
    ∃ b ∈ (LocalRank.layout (compiled g)).1, LocalRank.Tables.observeSite 4 8 (compiled g)
      (LocalRank.layout (compiled g)).2 (LocalRank.layout (compiled g)).2.distinctVars b = some r := by
  have thin := compiled_thin g
  have narrow := List.all_eq_true.mpr (fun c hc => decide_eq_true (thin c hc))
  have live := (XORSAT.solve_eq_true_iff _).mpr (compiled_affine_live good)
  simp only [LocalRank.Tables.collect,show (compiled g).2.all AffineBinaryAbsorption.binary = true from narrow,
    live,ite_true,LocalRank.Tables.finish] at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    obtain ⟨opt,placed,reply⟩ := List.mem_filterMap.mp hr
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp placed
    exact ⟨b,hb,eq.trans reply⟩
  · contradiction

attribute [local irreducible] compiled tables in
theorem raw_report_separated {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) {r : Report} (hr : r ∈ batch.2) :
    ReportElimination.separated batch r = true := by
  obtain ⟨b,hb,wrote⟩ := raw_report_observed good hit hr
  let ports := boundary (LocalRank.layout (compiled g)).2.distinctVars
  have namesR : r.1 = ports b := (LocalRank.Tables.observe_data wrote).1
  apply List.all_eq_true.mpr
  intro s hs
  obtain ⟨prior,neq⟩ := List.mem_filter.mp hs
  obtain ⟨d,hd,printed⟩ := raw_report_observed good hit prior
  have namesS : s.1 = ports d := (LocalRank.Tables.observe_data printed).1
  apply List.all_eq_true.mpr
  intro n hn
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  have hitR : n ∈ r.1 := List.contains_iff_mem.mp h
  have inB : n ∈ ports b := namesR ▸ hitR
  have inD : n ∈ ports d := namesS ▸ hn
  have here : n ∈ b := (boundary_mem.mp inB).1
  have there : n ∈ d := (boundary_mem.mp inD).1
  have same := region_agree (f := LocalRank.incidence (compiled g).1) hb hd here there
  subst d
  exact (bne_iff_ne.mp neq) (Option.some.inj (printed.symm.trans wrote))

attribute [local irreducible] compiled tables in
theorem raw_report_three_rows {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) {r : Report} (hr : r ∈ batch.2) :
    r.2.2.length = 3 := by
  obtain ⟨b,hb,wrote⟩ := raw_report_observed good hit hr
  obtain ⟨v,_,a,shape⟩ := raw_publish_data good hb wrote
  have nd := observe_positive_nodup (LocalRank.cross_width (compiled_thin g)) wrote
  have three := (List.nodup_finRange 3).map (stamps_distinct (code := visibleNames) shape.1)
  have same : r.2.2.Perm ((List.finRange 3).map (stampAt visibleNames a v)) := by
    apply (List.perm_ext_iff_of_nodup nd three).mpr
    intro p
    exact (shape.2 p).trans (by simp [List.mem_map,eq_comm])
  simpa using same.length_eq

theorem raw_capped_rejects_after_routing {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) {r : Report} (hr : r ∈ batch.2)
    (cap : Nat) : ∃ es,
      ReportElimination.separated batch r = true ∧ r.2.2.length = 3 ∧
      ReportElimination.signedExtract r.1 batch.1 = some es ∧
      CappedBoundaryCompiler.compile cap (ReportElimination.outside r.1 batch.1,ReportElimination.signedPackets es r) = none := by
  have ready := (LocalRank.Tables.collect_spec hit).1
  obtain ⟨es,route⟩ := signed_extract_binary ready.1 r.1
  refine ⟨es,raw_report_separated good hit hr,raw_report_three_rows good hit hr,route,?_⟩
  have thin : ProjectedPins.Binary (ReportElimination.outside r.1 batch.1) :=
    fun c hc => ready.1 c (List.mem_filter.mp hc).1
  have blocked := no_binary_report_projection (every_report_projection_fails good ready (raw_collected_reports good hit) hr)
  cases reply : CappedBoundaryCompiler.compile cap (ReportElimination.outside r.1 batch.1,
    ReportElimination.signedPackets es r) with
  | none => rfl
  | some f =>
    obtain ⟨width,relation⟩ := CappedBoundaryCompiler.compile_exact thin reply
    apply (blocked ⟨ReportElimination.outside r.1 batch.1 ++ f,
      fun c hc => (List.mem_append.mp hc).elim (thin c) (width c),fun a => ?_⟩).elim
    rw [CNF.eval_append,Bool.and_eq_true]
    exact (and_congr_right (relation a)).trans (ReportElimination.projected_signed_exact ready hr route a)

theorem raw_reports_skip_to_pairCut {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) (rankCap : Nat) :
    ContextElimination.decide rankCap batch = PairCut.decide rankCap batch := by
  obtain ⟨early,capped,plain⟩ := report_scans_stop good (LocalRank.Tables.collect_spec hit).1
    (raw_collected_reports good hit) rankCap 16
  simp only [ContextElimination.decide,(raw_entry_stalls good hit).2,Option.orElse_none,
    ContextElimination.decideAfterClosure,early,capped,ReportElimination.decide,plain]

theorem observed_raw_skip_to_pairCut (f : CNF Nat) (rankCap : Nat) :
    ContextElimination.decide rankCap (observedRaw f) = PairCut.decide rankCap (observedRaw f) := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  exact raw_reports_skip_to_pairCut (attack_graph_frame f) hit rankCap

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
