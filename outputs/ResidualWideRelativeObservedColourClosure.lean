import ResidualWideRelativeObservedColourReports
import ResidualWideRelativePaletteBarrier

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open ColourApexFold (Graph adjacent Proper Colourable)
open Entry.Exterior (Batch)
open CompatibilityClosure (Domain Domains)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open RelativePositiveBoundary.Barrier.ReadyImage (mutexRow)
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 2000000

def legal (g : Graph) (v w : Nat) (c d : Color) : Prop :=
  (v = w → c = d) ∧ (adjacent g v w = true → c ≠ d)

theorem adjacent_swap (g : Graph) (v w : Nat) : adjacent g v w = adjacent g w v := by
  simp [adjacent,Bool.or_comm]

theorem legal_swap {g : Graph} {v w : Nat} {c d : Color} (ok : legal g v w c d) :
    legal g w v d c :=
  ⟨fun eq => (ok.1 eq.symm).symm,fun adj eq => ok.2 (adjacent_swap g w v ▸ adj) eq.symm⟩

private theorem no_loop {g : Graph} (good : Frame g) (v : Nat) : adjacent g v v = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rcases (adjacent_iff ..).mp yes with seen | seen <;> exact good.loopless _ seen rfl

def bothOn (v w : Nat) (c d : Color) (n : Nat) : Bool := one v c n || one w d n

private theorem both_agree_left {g : Graph} {v w : Nat} {c d : Color} (ok : legal g v w c d)
    {b : Names} (shape : SameNames b v) {n : Nat} (hn : n ∈ b) :
    bothOn v w c d n = one v c n := by
  obtain ⟨i,rfl⟩ := scope_mem.mp ((shape n).mp hn)
  by_cases same : v = w
  · obtain rfl := ok.1 same
    subst w
    simp [bothOn]
  · simp [bothOn,one,key_eq,same]

private theorem exterior_pair_model {g : Graph} (good : Frame g) {v w : Nat} {c d : Color}
    (ok : legal g v w c d) : (exterior g).eval (bothOn v w c d) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨e,he,k,rfl⟩ := outside_data hr
  have splitBit (u : Nat) : bothOn v w c d (key u k) = true ↔
      (u = v ∧ k = c) ∨ (u = w ∧ k = d) := by simp [bothOn,one,key_eq]
  by_cases left : bothOn v w c d (key e.1 k) = true
  · have right : bothOn v w c d (key e.2 k) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      rcases splitBit e.1 |>.mp left with ⟨e1,h1⟩ | ⟨e1,h1⟩ <;>
        rcases splitBit e.2 |>.mp ht with ⟨e2,h2⟩ | ⟨e2,h2⟩
      · exact good.loopless e he (e1.trans e2.symm)
      · have edge : (v,w) ∈ g.2 := by simpa only [← e1,← e2] using he
        exact ok.2 ((adjacent_iff ..).mpr (Or.inl edge)) (h1.symm.trans h2)
      · have edge : (w,v) ∈ g.2 := by simpa only [← e1,← e2] using he
        exact ok.2 ((adjacent_iff ..).mpr (Or.inr edge)) (h2.symm.trans h1)
      · exact good.loopless e he (e1.trans e2.symm)
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,left,right]
  · have off := Bool.eq_false_iff.mpr left
    simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,off]

theorem compiled_pair {g : Graph} (good : Frame g) {v w : Nat} {b a : Names}
    (vb : SameNames b v) (wa : SameNames a w) (c d : Color) :
    checkPins (build (exterior g)) (stamp b (one v c) ++ stamp a (one w d)) = true ↔ legal g v w c d := by
  rw [ProjectedPins.Shared.pairwise_extend (outside_thin g),ProjectedPins.viable_exact (outside_thin g)]
  constructor
  · rintro ⟨f,fit,pinned⟩
    have reads (n : Nat) (hn : n ∈ b) : f n = one v c n :=
      pinned (n,one v c n) (List.mem_append_left _ (List.mem_map_of_mem hn))
    have reads' (n : Nat) (hn : n ∈ a) : f n = one w d n :=
      pinned (n,one w d n) (List.mem_append_right _ (List.mem_map_of_mem hn))
    have positive : f (key v c) = true := by simpa [one] using reads _ ((vb _).mpr (in_scope v c))
    have positive' : f (key w d) = true := by simpa [one] using reads' _ ((wa _).mpr (in_scope w d))
    refine ⟨?_,?_⟩
    · rintro rfl
      have eq := reads' (key v c) ((wa _).mpr (in_scope v c))
      exact (key_eq.mp (beq_iff_eq.mp (by simpa [one,positive] using eq.symm))).2
    · intro adj same
      subst d
      rcases (adjacent_iff ..).mp adj with vx | xv
      · have denied := (CNF.eval_eq_true_iff ..).mp fit _ (outside_used vx c)
        simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,positive,positive'] at denied
      · have denied := (CNF.eval_eq_true_iff ..).mp fit _ (outside_used xv c)
        simp [forbid,mutexRow,Clause.eval_cons,Literal.eval,positive,positive'] at denied
  · intro ok
    refine ⟨bothOn v w c d,exterior_pair_model good ok,?_⟩
    intro l hl
    rcases List.mem_append.mp hl with left | right
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp left
      exact both_agree_left ok vb hn
    · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp right
      have agree := both_agree_left (legal_swap ok) wa hn
      simpa [bothOn,Bool.or_comm] using agree

def stampAt (code : Nat ↪ Nat) (b : Names) (v : Nat) (c : Color) : Clause Nat :=
  Clause.relabel code (stamp b (one v c))

def DataAt (code : Nat ↪ Nat) (d : Domain) (v : Nat) (b : Names) : Prop :=
  SameNames b v ∧ ∀ r,r ∈ d ↔ ∃ c : Color,r = stampAt code b v c

structure ReportsAt (code : Nat ↪ Nat) (g : Graph) (batch : Batch) : Prop where
  frame : batch.1 = (exterior g).relabel code
  every : ∀ d ∈ domains batch,∃ v ∈ g.1,∃ b : Names,DataAt code d v b
  covers : ∀ v ∈ g.1,∃ d ∈ domains batch,∃ b : Names,DataAt code d v b

theorem data_at_row {code : Nat ↪ Nat} {d : Domain} {v : Nat} {b : Names}
    (h : DataAt code d v b) (c : Color) : stampAt code b v c ∈ d :=
  (h.2 _).mpr ⟨c,rfl⟩

theorem data_at_owner {code : Nat ↪ Nat} {d : Domain} {v w : Nat} {b a : Names}
    (h : DataAt code d v b) (j : DataAt code d w a) : v = w := by
  obtain ⟨c,eq⟩ := (j.2 _).mp (data_at_row h 0)
  have mem : (code (key v 0),true) ∈ stampAt code b v 0 := by
    have seen := (h.1 _).mpr (in_scope v 0)
    exact List.mem_map.mpr ⟨(key v 0,true),List.mem_map.mpr ⟨key v 0,seen,by simp [one]⟩,rfl⟩
  rw [eq] at mem
  unfold stampAt Clause.relabel at mem
  obtain ⟨l,hl,eqn⟩ := List.mem_map.mp mem
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
  have same : n = key v 0 := code.injective (congrArg Prod.fst eqn)
  exact scope_disjoint (in_scope v 0) (same ▸ (j.1 n).mp hn)

theorem relabel_thin (code : Nat → Nat) {f : CNF Nat} (thin : ProjectedPins.Binary f) :
    ProjectedPins.Binary (f.relabel code) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  simpa using thin _ hs

theorem check_relabel (code : Nat ↪ Nat) {f : CNF Nat} (thin : ProjectedPins.Binary f) (pins : Clause Nat) :
    checkPins (build (f.relabel code)) (pins.relabel code) = checkPins (build f) pins := by
  apply Bool.eq_iff_iff.mpr
  have narrow := relabel_thin code thin
  rw [ProjectedPins.Shared.pairwise_extend narrow,ProjectedPins.Shared.pairwise_extend thin,
    ProjectedPins.viable_exact narrow,ProjectedPins.viable_exact thin]
  constructor
  · rintro ⟨a,fit,pinned⟩
    refine ⟨a ∘ code,by simpa only [CNF.eval_relabel] using fit,?_⟩
    intro l hl
    exact pinned _ (List.mem_map_of_mem hl)
  · rintro ⟨a,fit,pinned⟩
    let w := Function.extend code a (fun _ => false)
    have stable : w ∘ code = a := Function.extend_comp code.injective _ _
    refine ⟨w,by simpa only [CNF.eval_relabel,stable] using fit,?_⟩
    intro l hl
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    exact (code.injective.extend_apply a _ s.1).trans (pinned s hs)

theorem compiled_pair_at {code : Nat ↪ Nat} {g : Graph} (good : Frame g) {v w : Nat} {b a : Names}
    (vb : SameNames b v) (wa : SameNames a w) (c d : Color) :
    checkPins (build ((exterior g).relabel code)) (stampAt code b v c ++ stampAt code a w d) = true ↔
      legal g v w c d := by
  have eq : stampAt code b v c ++ stampAt code a w d =
      Clause.relabel code (stamp b (one v c) ++ stamp a (one w d)) := by simp [stampAt,Clause.relabel]
  rw [eq,check_relabel code (outside_thin g),compiled_pair good vb wa]

section Relabel

variable {code : Nat ↪ Nat}

private def siteOracle (code : Nat ↪ Nat) (g : Graph) :=
  PinSummary.ExteriorScope.GuardImplicationTable.build ((exterior g).relabel code)

private theorem exterior_live_at (g : Graph) : checkPins (siteOracle code g) [] = true := by
  change checkPins (build ((exterior g).relabel code)) (Clause.relabel code []) = true
  rw [check_relabel code (outside_thin g)]
  rw [ProjectedPins.Shared.pairwise_extend (outside_thin g),ProjectedPins.viable_exact (outside_thin g)]
  refine ⟨fun _ => false,?_,by simp⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨e,_,c,rfl⟩ := outside_data hr
  simp [forbid,mutexRow,Clause.eval_cons,Literal.eval]

private theorem has_other (c : Color) : ∃ d : Color,d ≠ c := by fin_cases c <;> decide

private theorem three_mem_lt {A : Type} {l : List A} {x y z : A}
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    2 < l.length := by
  have nd : [x,y,z].Nodup := by simp [xy,xz,yz]
  exact nd.length_le_of_subset (l₂ := l) (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption)

private theorem distinct_domains {v w : Nat} {d e : Domain} {b a : Names}
    (left : DataAt code d v b) (right : DataAt code e w a) (diff : v ≠ w) : d ≠ e :=
  fun h => diff (data_at_owner (h ▸ left) right)

private theorem support_sweep {g : Graph} (good : Frame g) {batch : Batch} (rep : ReportsAt code g batch) :
    CompatibilityClosure.sweep (siteOracle code g) (domains batch) = domains batch := by
  unfold CompatibilityClosure.sweep
  conv_rhs => rw [← List.map_id (domains batch)]
  apply List.map_congr_left
  intro d hd
  obtain ⟨v,_,b,shape⟩ := rep.every d hd
  apply List.filter_eq_self.mpr
  intro p hp
  obtain ⟨c,rfl⟩ := (shape.2 _).mp hp
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨w,_,a,other⟩ := rep.every e he
  by_cases same : v = w
  · subst w
    exact List.any_eq_true.mpr ⟨_,data_at_row other c,
      (compiled_pair_at good other.1 shape.1 c c).mpr ⟨fun _ => rfl,by simp [no_loop good v]⟩⟩
  · obtain ⟨i,avoid⟩ := has_other c
    exact List.any_eq_true.mpr ⟨_,data_at_row other i,
      (compiled_pair_at good other.1 shape.1 i c).mpr ⟨fun h => (same h.symm).elim,fun _ => avoid⟩⟩

private theorem CC_neighbor {g : Graph} (good : Frame g) {batch : Batch}
    {u v : Nat} {d e : Domain} {a b : Names} (left : DataAt code d u a) (right : DataAt code e v b)
    (eIn : e ∈ domains batch) (touch : adjacent g u v = true) :
    e ∈ CompatibilityClosure.neighbors (siteOracle code g) (domains batch) d := by
  have diff : u ≠ v := fun h => by subst v; simp [no_loop good u] at touch
  have different := distinct_domains right left (Ne.symm diff)
  have fails : checkPins (siteOracle code g) (stampAt code a u 0 ++ stampAt code b v 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro pass
    exact ((compiled_pair_at good left.1 right.1 0 0).mp pass).2 touch rfl
  apply List.mem_dedup.mpr
  apply List.mem_filter.mpr
  exact ⟨List.mem_filter.mpr ⟨eIn,bne_iff_ne.mpr different⟩,
    List.any_eq_true.mpr ⟨_,data_at_row left 0,List.any_eq_true.mpr ⟨_,data_at_row right 0,by simp [fails]⟩⟩⟩

theorem support_step_stops_at {g : Graph} (good : Frame g) {batch : Batch} (rep : ReportsAt code g batch) :
    CompatibilityClosure.step (siteOracle code g) (domains batch) = none := by
  have noLeaf (d : Domain) (hd : d ∈ domains batch) :
      ¬ CompatibilityClosure.leaf (siteOracle code g) (domains batch) d = true := by
    obtain ⟨v,hv,b,hb⟩ := rep.every d hd
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,exc,eyc,ezc⟩ := good.neighbors v hv
    obtain ⟨dx,idx,bx,shapeX⟩ := rep.covers x hx
    obtain ⟨dy,idy,by_,shapeY⟩ := rep.covers y hy
    obtain ⟨dz,idz,bz,shapeZ⟩ := rep.covers z hz
    have many := three_mem_lt (CC_neighbor good hb shapeX idx exc) (CC_neighbor good hb shapeY idy eyc)
      (CC_neighbor good hb shapeZ idz ezc) (distinct_domains shapeX shapeY xy)
      (distinct_domains shapeX shapeZ xz) (distinct_domains shapeY shapeZ yz)
    intro leaf
    have small := of_decide_eq_true leaf
    omega
  have none := List.find?_eq_none.mpr noLeaf
  simp [CompatibilityClosure.step,support_sweep good rep,none]

theorem support_close_fixed_at {g : Graph} (good : Frame g) {batch : Batch} (rep : ReportsAt code g batch) :
    CompatibilityClosure.close (siteOracle code g) (domains batch) = domains batch := by
  let z : CompatibilityClosure.Loop := (siteOracle code g,true,domains batch)
  have first : CompatibilityClosure.tick (siteOracle code g,false,domains batch) = z := by
    simp [CompatibilityClosure.tick,support_step_stops_at good rep,z]
  have fixed : CompatibilityClosure.tick z = z := by simp [CompatibilityClosure.tick,z]
  simp only [CompatibilityClosure.close,Function.iterate_succ_apply,first,Function.iterate_fixed fixed]
  rfl

def boardAt (code : Nat ↪ Nat) (g : Graph) (batch : Batch) : Board := prepare (siteOracle code g) (domains batch)

private theorem domain_of {g : Graph} {batch : Batch} {v : Vertex} (hv : v ∈ (boardAt code g batch).1) :
    v.2 ∈ domains batch := by
  obtain ⟨⟨d,i⟩,used,rfl⟩ := List.mem_map.mp hv
  exact List.fst_mem_of_mem_zipIdx used

private theorem lift_domain {g : Graph} {batch : Batch} {d : Domain} (hd : d ∈ domains batch) :
    ∃ v ∈ (boardAt code g batch).1,v.2 = d := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp hd
  exact ⟨(i,d),List.mem_map.mpr ⟨(d,i),List.mem_zipIdx_iff_getElem?.mpr atIndex,rfl⟩,rfl⟩

private theorem board_pair {g : Graph} (good : Frame g) {batch : Batch} {t u : Vertex}
    (ht : t ∈ (boardAt code g batch).1) (hu : u ∈ (boardAt code g batch).1) {v w : Nat} {b a : Names}
    (lt : DataAt code t.2 v b) (rt : DataAt code u.2 w a) (c d : Color) :
    allowed (boardAt code g batch) (t.1,stampAt code b v c) (u.1,stampAt code a w d) = true ↔
      legal g v w c d := by
  have le : (t.1,stampAt code b v c) ∈ endpoints (boardAt code g batch).1 :=
    List.mem_flatMap.mpr ⟨t,ht,List.mem_map_of_mem (data_at_row lt c)⟩
  have re : (u.1,stampAt code a w d) ∈ endpoints (boardAt code g batch).1 :=
    List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem (data_at_row rt d)⟩
  rw [allowed_exact]
  simp only [boardAt,prepare_pair,siteOracle]
  change (_ ∈ endpoints (boardAt code g batch).1 ∧ _ ∈ endpoints (boardAt code g batch).1 ∧ _) ∧
    (_ ∈ endpoints (boardAt code g batch).1 ∧ _ ∈ endpoints (boardAt code g batch).1 ∧ _) ↔ _
  simp only [le,re,true_and,compiled_pair_at good lt.1 rt.1,compiled_pair_at good rt.1 lt.1]
  exact ⟨And.left,fun h => ⟨h,legal_swap h⟩⟩

private theorem board_live {g : Graph} (good : Frame g) {batch : Batch} {t : Vertex}
    (ht : t ∈ (boardAt code g batch).1) {v : Nat} {b : Names} (shape : DataAt code t.2 v b) (c : Color) :
    stampAt code b v c ∈ liveRows (boardAt code g batch) t :=
  live_exact.mpr ⟨data_at_row shape c,(board_pair good ht ht shape shape c c).mpr
    ⟨fun _ => rfl,by simp [no_loop good v]⟩⟩

private theorem board_neighbor {g : Graph} (good : Frame g) {batch : Batch} {t u : Vertex}
    (ht : t ∈ (boardAt code g batch).1) (hu : u ∈ (boardAt code g batch).1) {v w : Nat} {b a : Names}
    (lt : DataAt code t.2 v b) (rt : DataAt code u.2 w a) (touch : adjacent g v w = true) :
    u ∈ neighbors (boardAt code g batch) t := by
  have apart : u.1 ≠ t.1 := by
    intro h
    have eq : u = t := prepare_unique (siteOracle code g) (domains batch) _ hu _ ht h
    have same := data_at_owner (eq ▸ rt) lt
    subst w
    simp [no_loop good v] at touch
  have forbidden : allowed (boardAt code g batch) (t.1,stampAt code b v 0) (u.1,stampAt code a w 0) = false :=
    Bool.eq_false_iff.mpr fun hit => ((board_pair good ht hu lt rt 0 0).mp hit).2 touch rfl
  exact neighbor_exact.mpr ⟨others_exact.mpr ⟨hu,apart⟩,
    List.any_eq_true.mpr ⟨_,board_live good ht lt 0,
      List.any_eq_true.mpr ⟨_,board_live good hu rt 0,by simp [forbidden]⟩⟩⟩

private theorem get_vertex {g : Graph} {batch : Batch} (rep : ReportsAt code g batch) {v : Nat} (hv : v ∈ g.1) :
    ∃ t ∈ (boardAt code g batch).1,∃ b : Names,DataAt code t.2 v b := by
  obtain ⟨d,hd,b,shape⟩ := rep.covers v hv
  obtain ⟨t,ht,eq⟩ := lift_domain (code := code) (g := g) hd
  exact ⟨t,ht,b,eq.symm ▸ shape⟩

private theorem board_degree {g : Graph} (good : Frame g) {batch : Batch} (rep : ReportsAt code g batch)
    {t : Vertex} (ht : t ∈ (boardAt code g batch).1) : 2 < (neighbors (boardAt code g batch) t).length := by
  obtain ⟨v,hv,b,shape⟩ := rep.every _ (domain_of ht)
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,ex,ey,ez⟩ := good.neighbors v hv
  obtain ⟨ux,hux,bx,sx⟩ := get_vertex rep hx
  obtain ⟨uy,huy,by_,sy⟩ := get_vertex rep hy
  obtain ⟨uz,huz,bz,sz⟩ := get_vertex rep hz
  exact three_mem_lt (board_neighbor good ht hux shape sx ex) (board_neighbor good ht huy shape sy ey)
    (board_neighbor good ht huz shape sz ez) (fun h => xy (data_at_owner (h ▸ sx) sy))
    (fun h => xz (data_at_owner (h ▸ sx) sz)) (fun h => yz (data_at_owner (h ▸ sy) sz))

private theorem avoid_two (a b : Color) : ∃ c : Color,c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem board_helly_false {g : Graph} (good : Frame g) {batch : Batch} (rep : ReportsAt code g batch)
    {t : Vertex} (ht : t ∈ (boardAt code g batch).1) : Helly.recognizable (boardAt code g batch) t = false := by
  obtain ⟨v,hv,b,shape⟩ := rep.every _ (domain_of ht)
  obtain ⟨w,hw,_,_,_,_,_,_,_,touch,_,_⟩ := good.neighbors v hv
  obtain ⟨u,hu,a,other⟩ := get_vertex rep hw
  have adj := board_neighbor good ht hu shape other touch
  have distinct : v ≠ w := fun h => by subst w; simp [no_loop good v] at touch
  let e (c : Color) : Endpoint := (u.1,stampAt code a w c)
  let family := (List.finRange 3).map e
  have test (c d : Color) :
      Helly.supports (boardAt code g batch) t (stampAt code b v c) (e d) = true ↔ c ≠ d := by
    change allowed _ _ _ = true ↔ _
    exact (board_pair good ht hu shape other c d).trans
      ⟨fun h => h.2 touch,fun h => ⟨fun eq => (distinct eq).elim,fun _ => h⟩⟩
  have sub : ∀ p ∈ family,p ∈ Helly.supportFamily (boardAt code g batch) t := by
    intro p hp
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨row,isLive⟩ := live_exact.mp (board_live good hu other d)
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨u,adj,List.mem_map_of_mem row⟩,isLive⟩
  have pairs : Helly.PairwiseSupport (liveRows (boardAt code g batch) t) (Helly.supports (boardAt code g batch) t) family := by
    intro p hp q hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨r,rc,rd⟩ := avoid_two c d
    refine ⟨_,board_live good ht shape r,fun x hx => ?_⟩
    rcases List.mem_pair.mp hx with rfl | rfl
    · exact (test r c).mpr rc
    · exact (test r d).mpr rd
  apply Bool.eq_false_iff.mpr
  intro hit
  have nonempty : liveRows (boardAt code g batch) t ≠ [] := fun nil =>
    List.not_mem_nil (nil ▸ board_live good ht shape 0)
  obtain ⟨r,hr,every⟩ := Helly.common_of_scan nonempty hit family sub pairs
  obtain ⟨c,rfl⟩ := (shape.2 _).mp (live_exact.mp hr).1
  exact (test c c).mp (every _ (List.mem_map_of_mem (List.mem_finRange c))) rfl

theorem observed_board_stalled_at {g : Graph} (good : Frame g) {batch : Batch} (rep : ReportsAt code g batch) :
    Palette.Stalled (boardAt code g batch) := by
  have alive : dead (boardAt code g batch) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨t,ht,nil⟩ := List.any_eq_true.mp hit
    obtain ⟨v,_,b,shape⟩ := rep.every _ (domain_of ht)
    exact List.not_mem_nil (List.isEmpty_iff.mp nil ▸ board_live good ht shape 0)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ good.nonempty
  obtain ⟨v,hv,_,_⟩ := get_vertex rep ha
  have present : (boardAt code g batch).1 ≠ [] := fun h => List.not_mem_nil (h ▸ hv)
  have big (t : Vertex) (ht : t ∈ (boardAt code g batch).1) : eligible (boardAt code g batch) t = false := by
    simp [eligible,Nat.not_le_of_lt (board_degree good rep ht)]
  have first : (boardAt code g batch).1.find? (eligible (boardAt code g batch)) = none :=
    List.find?_eq_none.mpr (fun t ht => by simp [big t ht])
  have second : (boardAt code g batch).1.find? (Helly.candidate (boardAt code g batch)) = none :=
    List.find?_eq_none.mpr (fun t ht => by simp [Helly.candidate,big t ht,board_helly_false good rep ht])
  exact ⟨prepare_unique (siteOracle code g) (domains batch),by simp [step,alive,first],by simp [Helly.step,alive,second],
    by simp [inspect,alive,List.isEmpty_eq_false_iff.mpr present]⟩

theorem reports_entry_stalls_at {g : Graph} (good : Frame g) {batch : Batch}
    (rep : ReportsAt code g batch) :
    CompatibilityClosure.decide batch = none ∧ Helly.decide batch = none := by
  have noEmpty : (domains batch).any List.isEmpty = false := by
    apply List.any_eq_false.mpr
    intro d hd
    obtain ⟨v,hv,b,shape⟩ := rep.every d hd
    exact fun empty => List.not_mem_nil (List.isEmpty_iff.mp empty ▸ data_at_row shape 0)
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ good.nonempty
  obtain ⟨d,hd,_,_⟩ := rep.covers v hv
  have nonempty : (domains batch).isEmpty = false := List.isEmpty_eq_false_iff.mpr
    fun nil => List.not_mem_nil (nil ▸ hd)
  have no : CompatibilityClosure.inspect (siteOracle code g) (domains batch) = none := by
    simp [CompatibilityClosure.inspect,noEmpty,nonempty]
  have before := support_close_fixed_at good rep
  change CompatibilityClosure.inspect (build batch.1) (CompatibilityClosure.close (build batch.1) (domains batch)) =
    none ∧ (CompatibilityClosure.inspect (build batch.1) (CompatibilityClosure.close (build batch.1) (domains batch))).orElse
      (fun _ => Helly.decideDomains (build batch.1) (CompatibilityClosure.close (build batch.1) (domains batch))) = none
  rw [rep.frame]
  simp only [siteOracle] at before no
  rw [before,no]
  have live := exterior_live_at (code := code) g
  simp only [siteOracle] at live
  simp only [Helly.decideDomains,live,ite_true,Option.orElse_none,true_and]
  exact Palette.stalled_from_board (observed_board_stalled_at good rep)

end Relabel

private theorem refl_names : (⇑(Function.Embedding.refl Nat) : Nat → Nat) = id := rfl

private theorem reports_at_identity {g : Graph} {batch : Batch} (rep : Reports g batch) :
    ReportsAt (Function.Embedding.refl Nat) g batch := by
  refine ⟨by simpa only [refl_names,CNF.relabel_id] using rep.frame,?_,?_⟩
  · intro d hd
    obtain ⟨v,hv,b,shape⟩ := rep.every d hd
    exact ⟨v,hv,b,by simpa only [DataAt,Data,stampAt,refl_names,Clause.relabel_id] using shape⟩
  · intro v hv
    obtain ⟨d,hd,b,shape⟩ := rep.covers v hv
    exact ⟨d,hd,b,by simpa only [DataAt,Data,stampAt,refl_names,Clause.relabel_id] using shape⟩

def board (g : Graph) (batch : Batch) : Board := prepare (build (exterior g)) (domains batch)

theorem support_step_stops {g : Graph} (good : Frame g) {batch : Batch} (rep : Reports g batch) :
    CompatibilityClosure.step (build (exterior g)) (domains batch) = none := by
  simpa only [siteOracle,refl_names,CNF.relabel_id] using support_step_stops_at good (reports_at_identity rep)

theorem support_close_fixed {g : Graph} (good : Frame g) {batch : Batch} (rep : Reports g batch) :
    CompatibilityClosure.close (build (exterior g)) (domains batch) = domains batch := by
  simpa only [siteOracle,refl_names,CNF.relabel_id] using support_close_fixed_at good (reports_at_identity rep)

theorem observed_board_stalled {g : Graph} (good : Frame g) {batch : Batch} (rep : Reports g batch) :
    Palette.Stalled (board g batch) := by
  simpa only [boardAt,board,siteOracle,refl_names,CNF.relabel_id] using
    observed_board_stalled_at good (reports_at_identity rep)

theorem observed_entry_stalls {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 1 8 (state g) = some batch) :
    CompatibilityClosure.decide batch = none ∧ Helly.decide batch = none :=
  reports_entry_stalls_at good (reports_at_identity (collected_reports good hit))

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
