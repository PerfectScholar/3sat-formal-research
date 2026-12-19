import ResidualLinearPacketCycleRepresentatives

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)

set_option maxHeartbeats 2700000

def keyOf (p : Pick) : Nat := Fundamental.key p.2.1

def trueKeys (ps : Picks) : List Nat := (ps.filter (fun p => p.2.2)).map keyOf

def profile (ps : Picks) (v : Nat) : Bool := (trueKeys ps).contains v

theorem key_picked {ps : Picks} (nd : (edges ps).Nodup) {p : Pick} (hp : p ∈ ps) :
    profile ps (keyOf p) = p.2.2 := by
  cases bit : p.2.2
  · apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp on)
    obtain ⟨inList,hasTrue⟩ := List.mem_filter.mp hq
    have srcDistinct : ps.Nodup := List.Nodup.of_map (fun p : Pick => p.2.1) nd
    have unique := (List.nodup_map_iff_inj_on srcDistinct).mp nd
    have same := unique q inList p hp (Fundamental.key_injective eq)
    rw [same,bit] at hasTrue
    cases hasTrue
  · exact List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,bit⟩))

def fails (keys : List Nat) (r : Eqn) : Bool := !((r.vars.map keys.contains).sum == r.rhs)

def failure (ps : Picks) : Option Eqn :=
  let keys := trueKeys ps
  (Fundamental.build (edges ps)).find? (fails keys)

private theorem fails_exact (ps : Picks) (r : Eqn) : fails (trueKeys ps) r = true ↔ ¬ r.Holds (profile ps) := by
  change fails (trueKeys ps) r = true ↔ ¬ (r.vars.map (trueKeys ps).contains).sum = r.rhs
  simp [fails]

theorem no_failure {ps : Picks} (nd : (edges ps).Nodup) :
    failure ps = none ↔ ∃ a,Fits ps a := by
  have board : failure ps = none ↔ (Fundamental.build (edges ps)).Holds (profile ps) := by
    simp [failure,List.find?_eq_none,AffineSystem.Holds,fails_exact]
  rw [board,Fundamental.build_exact nd]
  constructor
  · rintro ⟨a,witness⟩
    exact ⟨a,fun p hp => (witness _ (List.mem_map_of_mem hp)).trans (key_picked nd hp)⟩
  · rintro ⟨a,yes⟩
    refine ⟨a,?_⟩
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact (yes p hp).trans (key_picked nd hp).symm

private theorem board_scope {es : List Edge} (nd : es.Nodup) {r : Eqn}
    (used : r ∈ Fundamental.build es) {v : Nat} (live : v ∈ r.vars) :
    ∃ e ∈ es,Fundamental.key e = v := by
  let tree := greedyTree es
  change r ∈ (Fundamental.chords es tree).map (Fundamental.row tree) at used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  change v ∈ Fundamental.key e :: (Fundamental.path tree e).map Fundamental.key at live
  rcases List.mem_cons.mp live with rfl | onPath
  · exact ⟨e,(List.mem_filter.mp he).1,rfl⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp onPath
    exact ⟨d,(greedyTree_spans nd).subset.subset (List.mem_filter.mp hd).1,rfl⟩

def involved (ps : Picks) (r : Eqn) : Picks :=
  ps.filter fun p => r.vars.contains (keyOf p)

def flipIndex (p : Pick) : Literal Nat := (p.1.1,!p.1.2)

def ban (ps : Picks) (r : Eqn) : Clause Nat := (involved ps r).map flipIndex

def learn (ms : Menus) (bs : List Bool) : Option (Clause Nat) :=
  let ps := select ms bs
  (failure ps).map (ban ps)

private theorem found_failure {ps : Picks} {r : Eqn} (hit : failure ps = some r) :
    r ∈ Fundamental.build (edges ps) ∧ ¬ r.Holds (profile ps) :=
  ⟨List.mem_of_find?_eq_some hit,(fails_exact _ _).mp (List.find?_some hit)⟩

theorem violated_subset {ps : Picks} (nd : (edges ps).Nodup) {r : Eqn}
    (used : r ∈ Fundamental.build (edges ps)) (bad : fails (trueKeys ps) r = true) :
    ¬ ∃ a,Fits (involved ps r) a := by
  rintro ⟨a,held⟩
  have contradiction := (fails_exact ps r).mp bad
  let env (v : Nat) := edgeBit a (v/2).unpair
  have atKey (e : Edge) : env (Fundamental.key e) = edgeBit a e := by
    have half : Fundamental.key e / 2 = edgeId e := by unfold Fundamental.key port; omega
    change edgeBit a (Fundamental.key e / 2).unpair = edgeBit a e
    rw [half,edgeId,Nat.unpair_pair]
  have joint : realized (edges ps) env := ⟨a,fun e _ => (atKey e).symm⟩
  have consistent := ((Fundamental.build_exact nd env).mpr joint) r used
  have agree (v : Nat) (live : v ∈ r.vars) : env v = profile ps v := by
    obtain ⟨e,he,eq⟩ := board_scope nd used live
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have liveKey : keyOf p ∈ r.vars := by
      change Fundamental.key p.2.1 ∈ r.vars
      rwa [eq]
    have inside : p ∈ involved ps r := List.mem_filter.mpr ⟨hp,List.contains_iff_mem.mpr liveKey⟩
    subst v
    exact ((atKey p.2.1).trans (held p inside)).trans (key_picked nd hp).symm
  apply contradiction
  unfold AffineEquation.Holds at consistent ⊢
  rwa [List.map_congr_left agree] at consistent

theorem failed_subset {ps : Picks} (nd : (edges ps).Nodup) {r : Eqn}
    (hit : failure ps = some r) : ¬ ∃ a,Fits (involved ps r) a :=
  violated_subset nd (List.mem_of_find?_eq_some hit) (List.find?_some hit)

private theorem decoded {ms : Menus} {bs : List Bool} {p : Pick} (used : p ∈ select ms bs) :
    p.1.2 = bitAt bs p.1.1 := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp used
  rfl

private theorem move_pick {ms : Menus} {bs next : List Bool} {p : Pick}
    (used : p ∈ select ms bs) (agree : bitAt next p.1.1 = p.1.2) : p ∈ select ms next := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp used
  change bitAt next m.2 = bitAt bs m.2 at agree
  exact List.mem_map.mpr ⟨m,hm,by simp [rowPick,agree]⟩

theorem learned_rejects {ms : Menus} {bs : List Bool} {c : Clause Nat}
    (hit : learn ms bs = some c) : c.eval (bitAt bs) = false := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp accepted
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  have chosen := decoded (List.mem_filter.mp hp).1
  cases bit : p.1.2 <;> simp [flipIndex,← chosen,bit] at truth

theorem learned_preserves {ms : Menus} (nd : (allEdges ms).Nodup) {bs : List Bool} {c : Clause Nat}
    (hit : learn ms bs = some c) {next : List Bool} {a : Potential} (good : Fits (select ms next) a) :
    c.eval (bitAt next) = true := by
  obtain ⟨r,rejected,rfl⟩ := Option.map_eq_some_iff.mp hit
  apply Bool.eq_true_of_not_eq_false
  intro missed
  apply failed_subset (selection_nodup nd bs) rejected
  refine ⟨a,fun p present => good p (move_pick (List.mem_filter.mp present).1 ?_)⟩
  have literal : flipIndex p ∈ ban (select ms bs) r := List.mem_map_of_mem present
  by_contra different
  have trueLit : bitAt next (flipIndex p).1 = (flipIndex p).2 := by
    cases old : p.1.2 <;> cases now : bitAt next p.1.1 <;> simp_all [flipIndex]
  have accepted := (Clause.eval_eq_true_iff (bitAt next) (ban (select ms bs) r)).mpr
    ⟨flipIndex p,literal,trueLit⟩
  exact Bool.false_ne_true (missed.symm.trans accepted)

theorem learn_none {ms : Menus} (nd : (allEdges ms).Nodup) (bs : List Bool) :
    learn ms bs = none ↔ ∃ a,Fits (select ms bs) a := by
  rw [learn,Option.map_eq_none_iff,no_failure (selection_nodup nd bs)]

theorem learned_bound {ms : Menus} (nd : (allEdges ms).Nodup) {bs : List Bool} {c : Clause Nat}
    (hit : learn ms bs = some c) : c.length ≤ (greedyTree (edges (select ms bs))).length + 1 := by
  obtain ⟨r,failed,rfl⟩ := Option.map_eq_some_iff.mp hit
  let ps := select ms bs
  have distinct := selection_nodup nd bs
  have distinctKeys : ((involved ps r).map keyOf).Nodup := by
    rw [show keyOf = Fundamental.key ∘ (fun p : Pick => p.2.1) from rfl,← List.map_map]
    apply List.Nodup.map Fundamental.key_injective
    exact distinct.sublist (List.filter_sublist.map _)
  have subset : (involved ps r).map keyOf ⊆ r.vars := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact List.contains_iff_mem.mp (List.mem_filter.mp hp).2
  have short := (List.subperm_of_subset distinctKeys subset).length_le
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp (found_failure failed).1
  exact Nat.le_trans (by simpa only [ban,List.length_map] using short) (Fundamental.row_width _ _)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives
