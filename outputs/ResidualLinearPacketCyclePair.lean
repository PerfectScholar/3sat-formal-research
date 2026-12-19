import ResidualLinearPacketCycleBatch

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 2300000

def names (r s : Eqn) : List Nat := (r.vars ++ s.vars).dedup

def merge (r s : Eqn) : Eqn := AffineRows.plus (names r s) r s

theorem merge_scope (r s : Eqn) : (merge r s).vars ⊆ r.vars ++ s.vars := by
  intro v hv
  exact List.mem_dedup.mp (List.mem_filter.mp hv).1

theorem merge_mem {r s : Eqn} (rd : r.vars.Nodup) (sd : s.vars.Nodup) (v : Nat) :
    v ∈ (merge r s).vars ↔ (v ∈ r.vars ∧ v ∉ s.vars) ∨ (v ∉ r.vars ∧ v ∈ s.vars) := by
  change (v ∈ (names r s).filter (fun w => XORSAT.coefficient r.vars w +
    XORSAT.coefficient s.vars w)) ↔ _
  rw [List.mem_filter,AffineRows.coefficient_mem _ rd,AffineRows.coefficient_mem _ sd]
  by_cases hr : v ∈ r.vars <;> by_cases hs : v ∈ s.vars <;>
    simp_all [names,List.contains_eq_mem,Bool.zero_eq_false]

private theorem filter_sum (ns : List Nat) (c a : Nat → Bool) :
    ((ns.filter c).map a).sum = (ns.map fun v => c v * a v).sum := by
  induction ns with
  | nil => rfl
  | cons v vs ih => cases h : c v <;> cases t : a v <;> simp [h,t,ih] <;> rfl

private theorem coeff_sum {ns : List Nat} (nd : ns.Nodup) (vs : List Nat)
    (scope : vs ⊆ ns) (a : Nat → Bool) :
    (ns.map fun v => XORSAT.coefficient vs v * a v).sum = (vs.map a).sum := by
  have same := (AffineRows.canonical_eval (⟨vs,(vs.map a).sum⟩ : Eqn) nd scope a).mpr rfl
  simpa only [AffineRows.canonical,AffineEquation.Holds,filter_sum] using same

theorem merge_value (r s : Eqn) (a : Nat → Bool) :
    ((merge r s).vars.map a).sum = (r.vars.map a).sum + (s.vars.map a).sum := by
  have nd : (names r s).Nodup := List.nodup_dedup _
  have rl : r.vars ⊆ names r s := fun _ h => List.mem_dedup.mpr (List.mem_append_left _ h)
  have sr : s.vars ⊆ names r s := fun _ h => List.mem_dedup.mpr (List.mem_append_right _ h)
  simp only [merge,AffineRows.plus,filter_sum,add_mul,List.sum_map_add]
  exact congrArg₂ (· + ·) (coeff_sum nd _ rl a) (coeff_sum nd _ sr a)

theorem merge_held {r s : Eqn} {a : Nat → Bool} (hr : r.Holds a) (hs : s.Holds a) :
    (merge r s).Holds a := by
  change ((merge r s).vars.map a).sum = r.rhs + s.rhs
  rw [merge_value]
  exact congrArg₂ (· + ·) hr hs

private theorem holds_congr {r : Eqn} {a b : Nat → Bool}
    (same : ∀ v ∈ r.vars, a v = b v) : r.Holds a ↔ r.Holds b := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left same]

def Guarded (pin : Nat → Prop) (a : Nat → Bool) (r : Eqn) : Prop :=
  (∀ v ∈ r.vars, pin v) → r.Holds a

def Preserves (pin : Nat → Prop) (scope : List Nat) (a b : Nat → Bool) : Prop :=
  ∀ v, pin v ∨ v ∉ scope → b v = a v

private theorem update_preserves {pin : Nat → Prop} {scope : List Nat} {v : Nat}
    (live : v ∈ scope) (free : ¬ pin v) (a : Nat → Bool) (t : Bool) :
    Preserves pin scope a (Function.update a v t) := by
  intro w hw
  apply Function.update_of_ne
  rintro rfl
  exact hw.elim free (fun h => h live)

theorem one_complete {pin : Nat → Prop} {a : Nat → Bool} {r : Eqn}
    (rd : r.vars.Nodup) (hr : Guarded pin a r) :
    ∃ b, Preserves pin r.vars a b ∧ r.Holds b := by
  classical
  by_cases all : ∀ v ∈ r.vars, pin v
  · exact ⟨a,fun _ _ => rfl,hr all⟩
  · push Not at all
    obtain ⟨v,live,free⟩ := all
    obtain ⟨t,ht⟩ := AffineRows.witness rd live a
    exact ⟨_,update_preserves live free a t,ht⟩

private theorem exclusive {pin : Nat → Prop} {a : Nat → Bool} {r s : Eqn} {v : Nat}
    (rd : r.vars.Nodup) (sd : s.vars.Nodup) (hr : v ∈ r.vars) (hs : v ∉ s.vars)
    (free : ¬ pin v) (guard : Guarded pin a s) :
    ∃ b, Preserves pin (r.vars ++ s.vars) a b ∧ r.Holds b ∧ s.Holds b := by
  obtain ⟨b,preserve,held⟩ := one_complete sd guard
  obtain ⟨t,ht⟩ := AffineRows.witness rd hr b
  refine ⟨Function.update b v t,?_,ht,?_⟩
  · intro w hw
    exact (update_preserves (List.mem_append_left s.vars hr) free b t w hw).trans
      (preserve w (hw.imp id (fun outside inside => outside (List.mem_append_right _ inside))))
  · apply (holds_congr (a := Function.update b v t) (b := b) ?_).mpr held
    intro w live
    exact Function.update_of_ne (by rintro rfl; exact hs live) _ _

theorem pair_complete {pin : Nat → Prop} {a : Nat → Bool} {r s : Eqn}
    (rd : r.vars.Nodup) (sd : s.vars.Nodup) (hr : Guarded pin a r)
    (hs : Guarded pin a s) (hm : Guarded pin a (merge r s)) :
    ∃ b, Preserves pin (r.vars ++ s.vars) a b ∧ r.Holds b ∧ s.Holds b := by
  classical
  by_cases left : ∃ v ∈ r.vars, v ∉ s.vars ∧ ¬ pin v
  · obtain ⟨v,vr,vs,vf⟩ := left
    exact exclusive rd sd vr vs vf hs
  by_cases right : ∃ v ∈ s.vars, v ∉ r.vars ∧ ¬ pin v
  · obtain ⟨v,vs,vr,vf⟩ := right
    obtain ⟨b,preserve,bs,br⟩ := exclusive sd rd vs vr vf hr
    refine ⟨b,fun w hw => preserve w (hw.imp id ?_),br,bs⟩
    simpa only [List.mem_append,or_comm] using (id : w ∉ r.vars ++ s.vars → w ∉ r.vars ++ s.vars)
  have merged : (merge r s).Holds a := by
    apply hm
    intro v hv
    by_contra free
    rcases (merge_mem rd sd v).mp hv with ⟨vr,vs⟩ | ⟨vr,vs⟩
    · exact left ⟨v,vr,vs,free⟩
    · exact right ⟨v,vs,vr,free⟩
  by_cases all : ∀ v ∈ r.vars, pin v
  · exact ⟨a,fun _ _ => rfl,hr all,hs fun v hv => by
      by_contra free
      by_cases vr : v ∈ r.vars
      · exact free (all v vr)
      · exact right ⟨v,hv,vr,free⟩⟩
  push Not at all
  obtain ⟨v,vr,free⟩ := all
  have outside : v ∉ (merge r s).vars := by
    intro hv
    have vs : v ∈ s.vars := by by_contra no; exact left ⟨v,vr,no,free⟩
    rcases (merge_mem rd sd v).mp hv with h | h
    · exact h.2 vs
    · exact h.1 vr
  obtain ⟨t,ht⟩ := AffineRows.witness rd vr a
  let b := Function.update a v t
  have bm : (merge r s).Holds b := (holds_congr (a := b) (b := a) (fun w hw =>
    Function.update_of_ne (by rintro rfl; exact outside hw) _ _)).mpr merged
  change ((merge r s).vars.map b).sum = r.rhs + s.rhs at bm
  change (r.vars.map b).sum = r.rhs at ht
  rw [merge_value,ht,add_left_cancel_iff] at bm
  exact ⟨b,update_preserves (List.mem_append_left _ vr) free a t,ht,bm⟩

abbrev Block := Eqn × Option Eqn

def originals (b : Block) : Equations := b.1 :: b.2.toList

def scope (b : Block) : List Nat := (originals b).flatMap (·.vars)

def tests (b : Block) : Equations :=
  match b.2 with
  | none => [b.1]
  | some s => [b.1,s,merge b.1 s]

theorem test_scope {b : Block} {r : Eqn} (hr : r ∈ tests b) : r.vars ⊆ scope b := by
  obtain ⟨r₀,_ | s⟩ := b
  · simp [tests] at hr
    subst r
    simp [scope,originals]
  · simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact fun _ h => List.mem_append_left _ h
    · exact fun _ h => by simpa [scope,originals] using (List.mem_append_right r₀.vars h)
    · simpa [scope,originals] using merge_scope r₀ s

theorem tests_held {b : Block} {a : Nat → Bool} (held : (originals b).Holds a) :
    (tests b).Holds a := by
  obtain ⟨x,_ | y⟩ := b
  · exact held
  · intro r hr
    simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hr
    have hx := held x (by simp [originals])
    have hy := held y (by simp [originals])
    rcases hr with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact merge_held hx hy

private theorem block_complete {pin : Nat → Prop} {a : Nat → Bool} {b : Block}
    (nd : ∀ r ∈ originals b, r.vars.Nodup)
    (guards : ∀ r ∈ tests b, Guarded pin a r) :
    ∃ w, Preserves pin (scope b) a w ∧ (originals b).Holds w := by
  obtain ⟨x,_ | y⟩ := b
  · obtain ⟨w,agree,held⟩ := one_complete (nd x (by simp [originals])) (guards x (by simp [tests]))
    exact ⟨w,by simpa [scope,originals] using agree,by simpa [originals,AffineSystem.Holds] using held⟩
  · obtain ⟨w,agree,hx,hy⟩ := pair_complete
      (nd x (by simp [originals])) (nd y (by simp [originals]))
      (guards x (by simp [tests])) (guards y (by simp [tests])) (guards (merge x y) (by simp [tests]))
    exact ⟨w,by simpa [scope,originals] using agree,by simpa [originals,AffineSystem.Holds] using And.intro hx hy⟩

theorem blocks_complete {pin : Nat → Prop} {a : Nat → Bool} (blocks : List Block)
    (apart : blocks.Pairwise (fun b c => (scope b).Disjoint (scope c)))
    (nd : ∀ b ∈ blocks, ∀ r ∈ originals b, r.vars.Nodup)
    (guards : ∀ b ∈ blocks, ∀ r ∈ tests b, Guarded pin a r) :
    ∃ w, (∀ v, pin v → w v = a v) ∧ ∀ b ∈ blocks, (originals b).Holds w := by
  induction blocks with
  | nil => exact ⟨a,fun _ _ => rfl,by simp⟩
  | cons b bs ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp apart
    obtain ⟨left,keepL,holdL⟩ := block_complete (nd b List.mem_cons_self) (guards b List.mem_cons_self)
    obtain ⟨right,keepR,holdR⟩ := ih tail
      (fun c hc => nd c (List.mem_cons_of_mem _ hc)) (fun c hc => guards c (List.mem_cons_of_mem _ hc))
    let w (v : Nat) := if v ∈ scope b then left v else right v
    refine ⟨w,fun v hv => ?_,?_⟩
    · unfold w
      split
      · exact keepL v (Or.inl hv)
      · exact keepR v hv
    · intro c hc r hr
      have within {d : Block} (hd : r ∈ originals d) {v : Nat} (hv : v ∈ r.vars) : v ∈ scope d :=
        List.mem_flatMap.mpr ⟨r,hd,hv⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (holds_congr (fun v hv => ite_eq_left (within hr hv))).mpr (holdL r hr)
      · apply (holds_congr (a := w) (b := right) ?_).mpr (holdR c hc r hr)
        intro v hv
        exact ite_eq_right (fun shared => List.disjoint_left.mp (apart c hc) shared (within hr hv))

def Layout (rows : Equations) (blocks : List Block) : Prop :=
  (∀ r, r ∈ blocks.flatMap originals ↔ r ∈ rows) ∧
    blocks.Pairwise (fun b c => (scope b).Disjoint (scope c))

def consequences (blocks : List Block) : Equations := blocks.flatMap tests

def selector (ms : Menus) (blocks : List Block) : CNF Nat :=
  let ps := Batch.catalogue ms
  let ks := trueKeys ps
  ((consequences blocks).filter (fails ks)).map (ban ps)

theorem fails_merge (keys : List Nat) (r s : Eqn) :
    fails keys (merge r s) = (fails keys r ^^ fails keys s) := by
  change (!(((merge r s).vars.map keys.contains).sum == r.rhs + s.rhs)) =
    (!((r.vars.map keys.contains).sum == r.rhs) ^^ !((s.vars.map keys.contains).sum == s.rhs))
  rw [merge_value]
  cases (r.vars.map keys.contains).sum <;> cases (s.vars.map keys.contains).sum <;>
    cases r.rhs <;> cases s.rhs <;> rfl

theorem tests_failure_bound (keys : List Nat) (b : Block) :
    ((tests b).filter (fails keys)).length ≤ 2 := by
  obtain ⟨r,_ | s⟩ := b
  · exact (List.length_filter_le _ _).trans (show 1 ≤ 2 by decide)
  · change ([r,s,merge r s].filter (fails keys)).length ≤ 2
    simp only [List.filter_cons,List.filter_nil,fails_merge]
    cases fails keys r <;> cases fails keys s <;> simp [Bool.xor]

theorem selector_size (ms : Menus) (blocks : List Block) :
    (selector ms blocks).length ≤ 2 * blocks.length := by
  let keys := trueKeys (Batch.catalogue ms)
  simp only [selector,List.length_map,consequences]
  change ((blocks.flatMap tests).filter (fails keys)).length ≤ 2 * blocks.length
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (tests_failure_bound keys b) ih |>.trans_eq (Nat.add_comm _ _)

private def pinned (ms : Menus) (bs : List Bool) (v : Nat) : Prop :=
  ∃ p ∈ select ms bs, keyOf p = v

private theorem row_key {es : List Edge} (nd : es.Nodup) {r : Eqn}
    (used : r ∈ Fundamental.build es) {v : Nat} (live : v ∈ r.vars) :
    ∃ e ∈ es, Fundamental.key e = v := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  change v ∈ Fundamental.key e :: (Fundamental.path (greedyTree es) e).map Fundamental.key at live
  rcases List.mem_cons.mp live with rfl | onPath
  · exact ⟨e,(List.mem_filter.mp he).1,rfl⟩
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp onPath
    exact ⟨d,(greedyTree_spans nd).subset.subset (List.mem_filter.mp hd).1,rfl⟩

theorem catalogue_key {ms : Menus} (nd : (allEdges ms).Nodup) {v : Nat}
    {r : Eqn} (used : r ∈ Batch.fullBoard ms) (live : v ∈ r.vars) :
    ∃ p ∈ Batch.catalogue ms, keyOf p = v := by
  obtain ⟨e,he,eq⟩ := row_key nd used live
  rw [← Batch.catalogue_edges ms] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact ⟨p,hp,eq⟩

private theorem pin_iff {ms : Menus} (nd : (allEdges ms).Nodup) {bs : List Bool} {p : Pick}
    (hp : p ∈ Batch.catalogue ms) : pinned ms bs (keyOf p) ↔ p.1.2 = bitAt bs p.1.1 := by
  have distinct : (edges (Batch.catalogue ms)).Nodup := by simpa [Batch.catalogue_edges] using nd
  constructor
  · rintro ⟨q,hq,same⟩
    have hq' := Batch.selected_in_catalogue ms bs hq
    have each := (List.nodup_map_iff_inj_on (List.Nodup.of_map (fun p : Pick => p.2.1) distinct)).mp distinct
    have eq := each q hq' p hp (Fundamental.key_injective same)
    exact (Batch.selected_iff hp).mp (eq ▸ hq)
  · intro read
    exact ⟨p,(Batch.selected_iff hp).mpr read,rfl⟩

private theorem ban_exact {ms : Menus} (nd : (allEdges ms).Nodup) (bs : List Bool) (r : Eqn)
    (keys : ∀ v ∈ r.vars, ∃ p ∈ Batch.catalogue ms, keyOf p = v) :
    (ban (Batch.catalogue ms) r).eval (bitAt bs) = true ↔ ¬ ∀ v ∈ r.vars, pinned ms bs v := by
  classical
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,truth⟩ all
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    obtain ⟨hp,hv⟩ := List.mem_filter.mp hp
    have same := (pin_iff nd hp).mp (all _ (List.contains_iff_mem.mp hv))
    cases h : p.1.2 <;> simp [flipIndex,← same,h] at truth
  · intro notAll
    push Not at notAll
    obtain ⟨v,hv,notPin⟩ := notAll
    obtain ⟨p,hp,rfl⟩ := keys v hv
    have differs : p.1.2 ≠ bitAt bs p.1.1 := fun h => notPin ((pin_iff nd hp).mpr h)
    refine ⟨flipIndex p,List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,List.contains_iff_mem.mpr hv⟩),?_⟩
    cases old : p.1.2 <;> cases on : bitAt bs p.1.1 <;> simp_all [flipIndex]

private theorem selector_guards {ms : Menus} (nd : (allEdges ms).Nodup) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) (bs : List Bool) :
    (selector ms blocks).eval (bitAt bs) = true ↔
      ∀ b ∈ blocks, ∀ r ∈ tests b, Guarded (pinned ms bs) (profile (Batch.catalogue ms)) r := by
  classical
  have keys (b : Block) (hb : b ∈ blocks) (r : Eqn) (hr : r ∈ tests b) (v : Nat) (hv : v ∈ r.vars) :
      ∃ p ∈ Batch.catalogue ms, keyOf p = v := by
    obtain ⟨q,hq,hv⟩ := List.mem_flatMap.mp (test_scope hr hv)
    exact catalogue_key nd ((ok.1 q).mp (List.mem_flatMap.mpr ⟨b,hb,hq⟩)) hv
  have fails_spec (r : Eqn) : fails (trueKeys (Batch.catalogue ms)) r = true ↔
      ¬ r.Holds (profile (Batch.catalogue ms)) := by
    change fails (trueKeys (Batch.catalogue ms)) r = true ↔
      ¬ (r.vars.map (trueKeys (Batch.catalogue ms)).contains).sum = r.rhs
    simp [fails]
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro sats b hb r hr all
    by_contra fail
    have row : r ∈ consequences blocks := List.mem_flatMap.mpr ⟨b,hb,hr⟩
    have cl : ban (Batch.catalogue ms) r ∈ selector ms blocks :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨row,(fails_spec r).mpr fail⟩)
    exact ((ban_exact nd bs r (keys b hb r hr)).mp (sats _ cl)) all
  · intro guards c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hr,hfail⟩ := List.mem_filter.mp hr
    obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr
    apply (ban_exact nd bs r (keys b hb r hr)).mpr
    intro all
    exact (fails_spec r).mp hfail (guards b hb r hr all)

theorem selector_exact {ms : Menus} (nd : (allEdges ms).Nodup) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) (bs : List Bool) :
    (selector ms blocks).eval (bitAt bs) = true ↔ ∃ a, Fits (select ms bs) a := by
  rw [selector_guards nd ok]
  have distinct : (edges (Batch.catalogue ms)).Nodup := by simpa [Batch.catalogue_edges] using nd
  constructor
  · intro guards
    obtain ⟨w,agree,held⟩ := blocks_complete blocks ok.2
      (fun b hb r hr => Batch.board_row_nodup ms nd ((ok.1 r).mp (List.mem_flatMap.mpr ⟨b,hb,hr⟩))) guards
    have board : (Batch.fullBoard ms).Holds w := by
      intro r hr
      obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp ((ok.1 r).mpr hr)
      exact held b hb r hr
    obtain ⟨a,realizes⟩ := (Fundamental.build_exact nd w).mp board
    refine ⟨a,fun p hp => ?_⟩
    have hcat := Batch.selected_in_catalogue ms bs hp
    have atEdge : p.2.1 ∈ allEdges ms := by
      rw [← Batch.catalogue_edges ms]
      exact List.mem_map_of_mem hcat
    exact (realizes _ atEdge).trans ((agree (keyOf p) ⟨p,hp,rfl⟩).trans (key_picked distinct hcat))
  · rintro ⟨a,fit⟩ b hb r hr all
    let w (v : Nat) := edgeBit a (v/2).unpair
    have atKey (e : Edge) : w (Fundamental.key e) = edgeBit a e := by
      have div : Fundamental.key e / 2 = edgeId e := by unfold Fundamental.key port; omega
      change edgeBit a (Fundamental.key e / 2).unpair = edgeBit a e
      rw [div,edgeId,Nat.unpair_pair]
    have board := (Fundamental.build_exact nd w).mpr ⟨a,fun e _ => (atKey e).symm⟩
    have original : (originals b).Holds w := fun q hq =>
      board q ((ok.1 q).mp (List.mem_flatMap.mpr ⟨b,hb,hq⟩))
    apply (holds_congr (a := w) (b := profile (Batch.catalogue ms)) ?_).mp (tests_held original r hr)
    intro v hv
    obtain ⟨p,hp,rfl⟩ := all v hv
    exact ((atKey p.2.1).trans (fit p hp)).trans
      (key_picked distinct (Batch.selected_in_catalogue ms bs hp)).symm

theorem selector_satisfiable {ms : Menus} (nd : (allEdges ms).Nodup) {blocks : List Block}
    (ok : Layout (Batch.fullBoard ms) blocks) :
    (selector ms blocks).Satisfiable ↔ ∃ bs a, Fits (select ms bs) a := by
  constructor
  · rintro ⟨a,sats⟩
    let bs := List.ofFn (fun i : Fin ms.length => a i.val)
    refine ⟨bs,(selector_exact nd ok bs).mp ((CNF.eval_eq_true_iff _ _).mpr ?_)⟩
    intro c hc
    obtain ⟨l,hl,agree⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp sats c hc)
    have lt : l.1 < ms.length := by
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      exact Batch.catalogue_index (List.mem_filter.mp hp).1
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,?_⟩
    have live : l.1 < bs.length := by simpa [bs] using lt
    simpa [bitAt,List.getElem?_eq_getElem live,bs] using agree
  · rintro ⟨bs,a,fit⟩
    exact ⟨bitAt bs,(selector_exact nd ok bs).mpr ⟨a,fit⟩⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch
