import AutarkyPrune
import SignedScopePadding

/-! An equisatisfiable padding with a provable minimum autarky size. -/
namespace ScopePadding

open Cslib Cslib.Complexity Cslib.Logic.PL Finset DistinctSupports AutarkyWidth
open Turing.MultiTapeTM ComputableInPolyTime

def autarkyCap (k : Nat) : Nat := 8 * k

private def base (k v : Nat) : Nat := if v = 0 ∨ 4 * k < v then 0 else 4 * k

private def left (k v i : Nat) : Nat := base k v + i + 1

private def right (k v i : Nat) : Nat := base k v + (2 * k + i) + 1

private def tester (k v i : Nat) : Clause Nat :=
  [(v, decide (k ≤ i)), (left k v i, true), (right k v i, true)]

private def near (k : Nat) (l : Literal Nat) : Bool := (l.1 != 0) && decide (l.1 ≤ k)

private def clearHub (l : Literal Nat) : Literal Nat := (l.1, l.2 && (l.1 != 0))

private def paintHub (k : Nat) (c : Clause Nat) : Clause Nat :=
  if c.any (near k) then c.map clearHub else c

private def testerRows (k v : Nat) : CNF Nat := (List.range (2 * k)).map (tester k v)

private def addTests (k : Nat) (g : CNF Nat) : CNF Nat :=
  g.map (paintHub k) ++ (g.distinctVars.filter (fun v => v != 0)).flatMap (testerRows k)

def autarkyPad (k : Nat) (f : CNF Nat) : CNF Nat := addTests k (pad (autarkyCap k) f)

private theorem paint_support (k : Nat) (c : Clause Nat) : support (paintHub k c) = support c := by
  unfold paintHub
  split <;> simp [support, clearHub, List.map_map, Function.comp_def]

private theorem paint_length (k : Nat) (c : Clause Nat) : (paintHub k c).length = c.length := by
  unfold paintHub
  split <;> simp

private theorem paint_source {k : Nat} {f : CNF Nat} {c : Clause Nat}
    (source : c ∈ f.relabel (renamed (autarkyCap k))) : paintHub k c = c := by
  unfold paintHub
  split
  · calc
      _ = c.map id := List.map_inj_left.mpr (by
        intro l hl
        have nonhub : l.1 ≠ 0 := fun eq =>
          source_excludes_aux source (by simp [fenceSize]) (support_mem.mpr ⟨l, hl, eq⟩)
        rcases l with ⟨v, s⟩
        change v ≠ 0 at nonhub
        cases s <;> simp [clearHub, nonhub])
      _ = c := List.map_id c
  · rfl

private theorem paint_triple (k : Nat) {a b : Nat} (positive : 0 < a) (ordered : a < b) :
    paintHub k (triple a b) = [(0, decide (k < a)), (a, true), (b, true)] := by
  have ha : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  by_cases bound : a ≤ k
  · simp [paintHub, triple, near, clearHub, ha, hb, bound, show ¬ k < a by omega]
  · simp [paintHub, triple, near, bound, show ¬ b ≤ k by omega, show k < a by omega]

private theorem pair_bounds {k v i : Nat} (hi : i < 2 * k) :
    0 < left k v i ∧ left k v i < right k v i ∧ right k v i < fenceSize (autarkyCap k) := by
  unfold left right base fenceSize autarkyCap
  split <;> omega

private theorem pair_other_side {k v i : Nat} (nonhub : v ≠ 0) (hi : i < 2 * k) :
    if v ≤ 4 * k then 4 * k < left k v i else right k v i ≤ 4 * k := by
  by_cases low : v ≤ 4 * k
  · simp [low, left, base, nonhub, show ¬ 4 * k < v by omega]
  · simp [low, right, base, show 4 * k < v by omega]
    omega

private theorem pair_avoids {k v i : Nat} (hi : i < 2 * k) :
    left k v i ≠ v ∧ right k v i ≠ v := by
  by_cases hub : v = 0
  · have h := pair_bounds (v := v) hi
    omega
  · have bounds := pair_bounds (v := v) hi
    have side := pair_other_side hub hi
    by_cases low : v ≤ 4 * k <;> simp only [low, ite_true, ite_false] at side <;> omega

private theorem pair_disjoint {k v i j : Nat} (hi : i < 2 * k) (hj : j < 2 * k) (diff : i ≠ j) :
    Disjoint ({left k v i, right k v i} : Finset Nat) {left k v j, right k v j} := by
  apply Finset.disjoint_left.mpr
  intro w wi wj
  simp only [Finset.mem_insert, Finset.mem_singleton] at wi wj
  unfold left right at wi wj
  omega

private theorem tester_mem (k : Nat) (f : CNF Nat) {v i : Nat}
    (used : v ∈ (pad (autarkyCap k) f).vars) (nonhub : v ≠ 0) (hi : i < 2 * k) :
    tester k v i ∈ autarkyPad k f := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨v, List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr used, by simp [nonhub]⟩, ?_⟩
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem tester_origin {k : Nat} {g : CNF Nat} {c : Clause Nat}
    (present : c ∈ (g.distinctVars.filter (fun v => v != 0)).flatMap (testerRows k)) :
    ∃ v ∈ g.vars, v ≠ 0 ∧ ∃ i < 2 * k, c = tester k v i := by
  obtain ⟨v, hv, row⟩ := List.mem_flatMap.mp present
  obtain ⟨i, hi, same⟩ := List.mem_map.mp row
  have inNames := List.mem_filter.mp hv
  exact ⟨v, CNF.mem_distinctVars.mp inNames.1, by simpa using inNames.2,
    i, List.mem_range.mp hi, same.symm⟩

private theorem base_mem (k : Nat) (f : CNF Nat) {c : Clause Nat}
    (present : c ∈ pad (autarkyCap k) f) : paintHub k c ∈ autarkyPad k f :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c, present, rfl⟩)

private theorem tester_support (k v i : Nat) :
    support (tester k v i) = {v, left k v i, right k v i} := by
  simp [tester, support_triple]

theorem autarkyPad_retains (k : Nat) (f : CNF Nat) :
    RetainsIncidence (pad (autarkyCap k) f) (autarkyPad k f) := by
  constructor
  · intro c hc
    exact ⟨paintHub k c, base_mem k f hc, paint_support k c⟩
  intro v hv
  obtain ⟨c, hc, has⟩ := vars_iff_support.mp hv
  rcases List.mem_append.mp hc with kept | added
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp kept
    exact vars_iff_support.mpr ⟨d, hd, paint_support k d ▸ has⟩
  · obtain ⟨w, hw, _, i, hi, rfl⟩ := tester_origin added
    have bounds := pair_bounds (v := w) hi
    simp only [tester_support, Finset.mem_insert, Finset.mem_singleton] at has
    rcases has with rfl | rfl | rfl
    · exact hw
    · exact aux_used _ f (by omega)
    · exact aux_used _ f bounds.2.2

private def signCount (rows : CNF Nat) (v : Nat) (b : Bool) : Nat :=
  (rows.filter fun c => c.contains (v,b)).length

private theorem signCount_append (a b : CNF Nat) (v : Nat) (sign : Bool) :
    signCount (a ++ b) v sign = signCount a v sign + signCount b v sign := by
  simp [signCount,List.filter_append]

private theorem tester_positive_count (k v w : Nat) :
    signCount (testerRows k w) v false ≤ signCount (testerRows k w) v true := by
  by_cases same : w = v
  · subst w
    let early := (List.range k).map (tester k v)
    let late := (List.range k).map (fun i => tester k v (k+i))
    have allRows : testerRows k v = early ++ late := by
      simp only [testerRows,show 2*k = k+k by omega,List.range_add,List.map_append,List.map_map]
      rfl
    have neg : (late.filter fun c => c.contains (v,false)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      simp [tester,show k ≤ k+i by omega]
    have pos : (late.filter fun c => c.contains (v,true)) = late := by
      apply List.filter_eq_self.mpr
      intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      simp [tester,show k ≤ k+i by omega]
    have bound : signCount early v false ≤ k := by
      simpa only [signCount,early,List.length_map,List.length_range] using
        List.length_filter_le (fun c : Clause Nat => c.contains (v,false)) early
    have zero : signCount late v false = 0 := by simp only [signCount,neg,List.length_nil]
    have full : signCount late v true = k := by simp only [signCount,pos,late,List.length_map,List.length_range]
    rw [allRows,signCount_append,signCount_append,zero,full]
    omega
  · have empty : ((testerRows k w).filter fun c => c.contains (v,false)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      simp [tester,Ne.symm same]
    simp only [signCount,empty,List.length_nil,Nat.zero_le]

/-- Every nonhub auxiliary name has a strictly positive clause-occurrence margin.
    Tester blocks have balanced root signs; their other literals are all positive. -/
theorem autarkyPad_aux_count (k : Nat) (f : CNF Nat) (v : Nat)
    (positive : 0 < v) (within : v < fenceSize (autarkyCap k)) :
    ((autarkyPad k f).filter fun c => c.contains (v,false)).length <
      ((autarkyPad k f).filter fun c => c.contains (v,true)).length := by
  let g := pad (autarkyCap k) f
  let baseRows := g.map (paintHub k)
  let roots := g.distinctVars.filter (fun w => w != 0)
  have nonhub : v ≠ 0 := by omega
  have noNeg : (baseRows.filter fun c => c.contains (v,false)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc bad
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have occ := List.contains_iff_mem.mp bad
    rcases pad_origin (autarkyCap k) f r hr with source | ⟨a,b,ha,hab,rfl⟩
    · rw [paint_source source] at occ
      exact source_excludes_aux source within (support_mem.mpr ⟨(v,false),occ,rfl⟩)
    · rw [paint_triple k ha hab] at occ
      simp [nonhub] at occ
  have somePos : ∃ c ∈ baseRows, c.contains (v,true) = true := by
    by_cases first : v = 1
    · subst v
      have fence := fence_mem (autarkyCap k) 1 2 (by decide) (by decide)
        (by unfold fenceSize autarkyCap; omega)
      refine ⟨paintHub k (triple 1 2),List.mem_map_of_mem (List.mem_append_right _ fence),?_⟩
      rw [paint_triple k (show 0 < 1 by decide) (show 1 < 2 by decide)]
      simp
    · have order : 1 < v := by omega
      have fence := fence_mem (autarkyCap k) 1 v (by decide) order within
      refine ⟨paintHub k (triple 1 v),List.mem_map_of_mem (List.mem_append_right _ fence),?_⟩
      rw [paint_triple k (show 0 < 1 by decide) order]
      simp
  have basePos : 0 < signCount baseRows v true := by
    obtain ⟨c,hc,hit⟩ := somePos
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hc,hit⟩)
  have baseNeg : signCount baseRows v false = 0 := by simp only [signCount,noNeg,List.length_nil]
  have tests (names : List Nat) :
      signCount (names.flatMap (testerRows k)) v false ≤
        signCount (names.flatMap (testerRows k)) v true := by
    induction names with
    | nil => rfl
    | cons w tail ih =>
      rw [List.flatMap_cons,signCount_append,signCount_append]
      exact Nat.add_le_add (tester_positive_count k v w) ih
  change signCount (baseRows ++ roots.flatMap (testerRows k)) v false <
    signCount (baseRows ++ roots.flatMap (testerRows k)) v true
  rw [signCount_append,signCount_append,baseNeg]
  have bound := tests roots
  omega

private theorem hub_tester_mem (k : Nat) (f : CNF Nat) {i : Nat} (hi : i < 2 * k) :
    tester k 0 i ∈ autarkyPad k f := by
  have bounds := pair_bounds (v := 0) hi
  have row := fence_mem (autarkyCap k) _ _ bounds.1 bounds.2.1 bounds.2.2
  have painted := base_mem k f (List.mem_append_right _ row)
  rw [paint_triple k bounds.1 bounds.2.1] at painted
  have same : (k < left k 0 i) ↔ k ≤ i := by simp [left, base]
  simpa [tester, same] using painted

theorem autarkyPad_test_row (k : Nat) (f : CNF Nat) {v i : Nat}
    (used : v ∈ (autarkyPad k f).vars) (hi : i < 2 * k) :
    let offset := if v = 0 ∨ 4*k < v then 0 else 4*k
    [(v,decide (k ≤ i)),(offset+i+1,true),(offset+(2*k+i)+1,true)] ∈ autarkyPad k f := by
  change tester k v i ∈ autarkyPad k f
  by_cases h : v = 0
  · subst v
    exact hub_tester_mem k f hi
  · exact tester_mem k f ((autarkyPad_retains k f).names_included used) h hi

theorem autarkyPad_both_signs (k : Nat) (positive : 0 < k) (f : CNF Nat) {v : Nat}
    (used : v ∈ (autarkyPad k f).vars) (sign : Bool) : ∃ c ∈ autarkyPad k f, (v,sign) ∈ c := by
  let i := if sign then k else 0
  have low : i < 2*k := by cases sign <;> simp [i] <;> omega
  have bit : decide (k ≤ i) = sign := by cases sign <;> simp [i,show k ≠ 0 by omega]
  have present : tester k v i ∈ autarkyPad k f := by
    by_cases hub : v = 0
    · subst v
      exact hub_tester_mem k f low
    · exact tester_mem k f ((autarkyPad_retains k f).names_included used) hub low
  exact ⟨_,present,by simp [tester,bit]⟩

theorem autarkyPad_hub (k : Nat) (f : CNF Nat) {v : Nat} (used : v ∈ (autarkyPad k f).vars) :
    ∃ r ∈ autarkyPad k f, v ∈ support r ∧ 0 ∈ support r := by
  have retains := autarkyPad_retains k f
  obtain ⟨c,hc,hit,hub⟩ := incident_aux _ f v (retains.names_included used) 0 (by simp [fenceSize])
  obtain ⟨r,hr,same⟩ := retains.support_covered c hc
  exact ⟨r,hr,same.symm ▸ (SupportBlindRecovery.touches_iff v c).mp hit,
    same.symm ▸ support_mem.mpr ⟨(0,true),hub,rfl⟩⟩

theorem autarkyPad_hub_with (k : Nat) (f : CNF Nat) {v : Nat} (used : v ∈ (autarkyPad k f).vars)
    {slot : Nat} (nonzero : slot ≠ 0) (bounded : slot < fenceSize (autarkyCap k)) :
    ∃ r ∈ autarkyPad k f, 0 ∈ support r ∧ v ∈ support r ∧ (slot,true) ∈ r := by
  obtain ⟨c,hc,hit,atSlot⟩ := incident_aux _ f v ((autarkyPad_retains k f).names_included used) slot bounded
  have vSupport := (SupportBlindRecovery.touches_iff v c).mp hit
  have slotSupport : slot ∈ support c := support_mem.mpr ⟨(slot,true),atSlot,rfl⟩
  obtain source | ⟨a,b,ha,hab,rfl⟩ := pad_origin (autarkyCap k) f c hc
  · exact (source_excludes_aux source bounded slotSupport).elim
  · have rPresent := base_mem k f hc
    refine ⟨_,rPresent,?_,(paint_support k _).symm ▸ vSupport,?_⟩
    · rw [paint_support]
      simp [triple,support_triple]
    · rw [paint_triple k ha hab]
      simpa [triple,nonzero] using atSlot

theorem autarkyPad_hub_sign {k : Nat} {f : CNF Nat} {r : Clause Nat}
    (used : r ∈ autarkyPad k f) (hub : 0 ∈ support r)
    {l : Literal Nat} (lit : l ∈ r) (nonhub : l.1 ≠ 0) : l.2 = true := by
  rcases List.mem_append.mp used with older | added
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp older
    rw [paint_support] at hub
    obtain source | ⟨a,b,ha,hab,rfl⟩ := pad_origin (autarkyCap k) f c hc
    · exact (source_excludes_aux source (by simp [fenceSize]) hub).elim
    · rw [paint_triple k ha hab] at lit
      obtain rfl | rfl | rfl := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using lit
      · exact (nonhub rfl).elim
      · rfl
      · rfl
  · obtain ⟨v,_,v0,i,hi,rfl⟩ := tester_origin added
    have bounds := pair_bounds (v := v) hi
    simp only [tester_support,Finset.mem_insert,Finset.mem_singleton] at hub
    omega

theorem autarkyPad_empty_names (k v : Nat) :
    v ∈ (autarkyPad k []).vars ↔ v < fenceSize (autarkyCap k) := by
  rw [(autarkyPad_retains k []).names_eq]
  constructor
  · intro hv
    obtain small | ⟨w,hw,_⟩ := name_origin (autarkyCap k) [] v hv
    · exact small
    · exact (List.not_mem_nil (a := w) hw).elim
  · exact aux_used _ _

private theorem painted_triple_mem {k : Nat} {f : CNF Nat} {a b : Nat}
    (ha : 0 < a) (hab : a < b) (used : triple a b ∈ pad (autarkyCap k) f) :
    [(0,decide (k < a)),(a,true),(b,true)] ∈ autarkyPad k f :=
  paint_triple k ha hab ▸ base_mem k f used

/-- Among distinct nonhub names the hub links a pair exactly when it meets the fence. -/
theorem autarkyPad_hub_link_iff (k : Nat) (f : CNF Nat) {v w : Nat}
    (vUsed : v ∈ (autarkyPad k f).vars) (wUsed : w ∈ (autarkyPad k f).vars)
    (vHub : v ≠ 0) (wHub : w ≠ 0) (different : v ≠ w) :
    (∃ r ∈ autarkyPad k f, 0 ∈ support r ∧ v ∈ support r ∧ w ∈ support r) ↔
      v < fenceSize (autarkyCap k) ∨ w < fenceSize (autarkyCap k) := by
  constructor
  · rintro ⟨r, hr, hub, hv, hw⟩
    rcases List.mem_append.mp hr with kept | added
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp kept
      rw [paint_support] at hub hv hw
      rcases List.mem_append.mp hq with pref | fromFence
      · rcases List.mem_append.mp pref with fromSource | fromSpokes
        · exact (source_excludes_aux fromSource (by simp [fenceSize]) hub).elim
        · obtain ⟨x, _, spoke⟩ := List.mem_flatMap.mp fromSpokes
          obtain ⟨a, _, aSmall, rfl⟩ := spokes_origin (autarkyCap k) x q spoke
          simp only [triple, support_triple, Finset.mem_insert, Finset.mem_singleton] at hv hw
          omega
      · obtain ⟨a, b, _, order, bSmall, rfl⟩ := fence_origin (autarkyCap k) q fromFence
        simp only [triple, support_triple, Finset.mem_insert, Finset.mem_singleton] at hv
        omega
    · obtain ⟨u, _, nonhub, i, hi, rfl⟩ := tester_origin added
      have bounds := pair_bounds (v := u) hi
      simp only [tester_support, Finset.mem_insert, Finset.mem_singleton] at hub
      omega
  · rintro (bounded | bounded)
    · obtain ⟨r, hr, hub, hw, lit⟩ := autarkyPad_hub_with k f wUsed vHub bounded
      exact ⟨r, hr, hub, support_mem.mpr ⟨(v,true),lit,rfl⟩, hw⟩
    · obtain ⟨r, hr, hub, hv, lit⟩ := autarkyPad_hub_with k f vUsed wHub bounded
      exact ⟨r, hr, hub, hv, support_mem.mpr ⟨(w,true),lit,rfl⟩⟩

theorem autarkyPad_hub_both (k : Nat) (positive : 0 < k) (f : CNF Nat) {v : Nat}
    (large : k < v) (used : v ∈ (autarkyPad k f).vars) :
    ∀ b : Bool, ∃ r ∈ autarkyPad k f, (0,b) ∈ r ∧ v ∈ support r := by
  have src := (autarkyPad_retains k f).names_included used
  have firstFence (a z : Nat) (ha : 0 < a) (az : a < z) (hz : z < fenceSize (autarkyCap k)) :
      [(0,decide (k < a)),(a,true),(z,true)] ∈ autarkyPad k f :=
    painted_triple_mem ha az (List.mem_append_right _ (fence_mem _ a z ha az hz))
  rcases name_origin (autarkyCap k) f v src with inside | ⟨w,hw,rfl⟩
  · intro b
    cases b
    · have frow := firstFence 1 v (by decide) (by omega) inside
      refine ⟨_,frow,by simp [show ¬ k < 1 by omega],by simp [support_triple]⟩
    · by_cases adjacent : v = k+1
      · have fin := firstFence v (v+1) (by omega) (by omega)
          (by unfold fenceSize autarkyCap; omega)
        exact ⟨_,fin,by simp [large],by simp [support_triple]⟩
      · have fin := firstFence (k+1) v (by omega) (by omega) inside
        exact ⟨_,fin,by simp,by simp [support_triple]⟩
  · intro b
    let a := if b then k+1 else 1
    have aPos : 0 < a := by cases b <;> simp [a]
    have aBound : a < fenceSize (autarkyCap k) := by
      cases b <;> simp [a,fenceSize,autarkyCap]; omega
    have ord : a < renamed (autarkyCap k) w := by unfold renamed; omega
    have spokes := List.mem_flatMap.mpr ⟨w,CNF.mem_distinctVars.mpr hw,spokes_mem _ w a aPos aBound⟩
    have fin := painted_triple_mem (f := f) aPos ord (List.mem_append_left _
      (List.mem_append_right (f.relabel (renamed (autarkyCap k))) spokes))
    have sign : decide (k < a) = b := by cases b <;> simp [a,show ¬ k < 1 by omega]
    exact ⟨_,fin,by simp [sign],by simp [support_triple]⟩

theorem autarkyPad_low_bridge (k : Nat) (f : CNF Nat) {v : Nat}
    (nonhub : 0 < v) (low : v ≤ k) (used : v ∈ (autarkyPad k f).vars) :
    ∃ w ∈ (autarkyPad k f).vars, k < w ∧
      ∀ b : Bool, ∃ r ∈ autarkyPad k f, (v,b) ∈ r ∧ w ∈ support r := by
  let w := left k v 0
  have below : 0 < 2*k := by omega
  have wb := pair_bounds (v := v) (i := 0) below
  have bigger : k < w := by
    have low' : ¬ 4*k < v := by omega
    simp only [w,left,base,show v ≠ 0 by omega,low',or_self,ite_false]
    omega
  have weak := tester_mem k f ((autarkyPad_retains k f).names_included used) (by omega) below
  have member : w ∈ (autarkyPad k f).vars := CNF.mem_vars.mpr ⟨_,weak,true,by simp [tester,w]⟩
  refine ⟨w,member,bigger,?_⟩
  intro b
  cases b
  · have neg : ¬ k ≤ 0 := by omega
    exact ⟨_,weak,by simp [tester,neg],by simp [tester_support,w]⟩
  · have ord : v < w := by omega
    have r := fence_mem (autarkyCap k) v w nonhub ord (wb.2.1.trans wb.2.2)
    have added := painted_triple_mem (k := k) (f := f) nonhub ord (List.mem_append_right _ r)
    exact ⟨_,added,by simp,by simp [support_triple]⟩

theorem autarkyPad_no_small (k : Nat) (f : CNF Nat) : NoSmallAutarky (autarkyPad k f) k := by
  intro assigned value sub nonempty safe
  obtain ⟨v, present⟩ := nonempty
  have used := (autarkyPad_retains k f).names_included (List.mem_toFinset.mp (sub present))
  let index (i : Fin k) : Nat := if value v then i.val else k + i.val
  have below (i : Fin k) : index i < 2 * k := by
    have bound := i.isLt
    unfold index
    split <;> omega
  have different : Function.Injective index := by
    intro i j equal
    apply Fin.ext
    unfold index at equal
    split at equal <;> omega
  have rows (i : Fin k) : tester k v (index i) ∈ autarkyPad k f := by
    by_cases h : v = 0
    · subst v
      exact hub_tester_mem k f (below i)
    · exact tester_mem k f used h (below i)
  have sign (i : Fin k) : decide (k ≤ index i) = !(value v) := by
    have bound := i.isLt
    cases h : value v <;> simp [index, h, show ¬ k ≤ i.val by omega]
  have bound := width_of_disjoint_pairs safe present (fun i => left k v (index i))
    (fun i => right k v (index i)) (fun i => by simpa [tester, sign i] using rows i)
    (fun i => pair_avoids (below i)) (by
      intro i j diff
      exact pair_disjoint (below i) (below j) (different.ne diff))
  omega

private theorem tester_shape {k v i : Nat} (hi : i < 2 * k) :
    (tester k v i).length = 3 ∧ (support (tester k v i)).card = 3 := by
  have different := pair_avoids (v := v) hi
  have order := (pair_bounds (v := v) hi).2.1
  refine ⟨rfl, ?_⟩
  simp [tester_support, different.1.symm, different.2.symm, order.ne]

private theorem same_tester {k v w i j : Nat} (nonhubV : v ≠ 0) (nonhubW : w ≠ 0)
    (hi : i < 2 * k) (hj : j < 2 * k)
    (same : support (tester k v i) = support (tester k w j)) : tester k v i = tester k w j := by
  have inW (x : Nat) (present : x ∈ support (tester k v i)) :
      x = w ∨ x = left k w j ∨ x = right k w j := by
    have shared : x ∈ support (tester k w j) := same ▸ present
    simpa only [tester_support, Finset.mem_insert, Finset.mem_singleton] using shared
  have vc := inW v (by simp [tester_support])
  have lc := inW (left k v i) (by simp [tester_support])
  have rc := inW (right k v i) (by simp [tester_support])
  have vL := (pair_bounds (v := v) hi).2.1
  have wL := (pair_bounds (v := w) hj).2.1
  have sideV := pair_other_side nonhubV hi
  have sideW := pair_other_side nonhubW hj
  have equalV : v = w := by
    by_cases loV : v ≤ 4 * k <;> by_cases loW : w ≤ 4 * k <;>
      simp only [loV, loW, ite_true, ite_false] at sideV sideW <;> omega
  subst w
  have avoid := pair_avoids (v := v) hi
  unfold left right at lc
  have equalI : i = j := by
    have nonV := avoid.1
    unfold left at nonV
    omega
  subst j
  rfl

private theorem base_tester_different {k : Nat} {f : CNF Nat} {c : Clause Nat} {v i : Nat}
    (inBase : c ∈ pad (autarkyCap k) f) (nonhub : v ≠ 0) (hi : i < 2 * k) :
    support c ≠ support (tester k v i) := by
  intro same
  have bounds := pair_bounds (v := v) hi
  rcases pad_origin (autarkyCap k) f c inBase with source | ⟨a, b, _, _, rfl⟩
  · have inside : left k v i ∈ support (tester k v i) := by simp [tester_support]
    exact source_excludes_aux source (by omega) (same.symm ▸ inside)
  · have inside : 0 ∈ support (tester k v i) := same ▸ (by simp [triple, support_triple])
    have leftNonzero : 0 ≠ left k v i := by omega
    have rightNonzero : 0 ≠ right k v i := by omega
    simp [tester_support, nonhub.symm, leftNonzero, rightNonzero] at inside

theorem autarkyPad_shape (k : Nat) (f : CNF Nat) (shape : DistinctThree f) :
    DistinctThree (autarkyPad k f) := by
  have padded := pad_shape (autarkyCap k) f shape
  constructor
  · intro c hc
    rcases List.mem_append.mp hc with kept | added
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp kept
      simpa only [paint_length, paint_support] using padded.1 d hd
    · obtain ⟨v, _, _, i, hi, rfl⟩ := tester_origin added
      exact tester_shape hi
  · intro c hc d hd equal
    rcases List.mem_append.mp hc with keptC | addedC <;> rcases List.mem_append.mp hd with keptD | addedD
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp keptC
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp keptD
      rw [paint_support, paint_support] at equal
      rw [padded.2 a ha b hb equal]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp keptC
      obtain ⟨v, _, nonhub, i, hi, rfl⟩ := tester_origin addedD
      rw [paint_support] at equal
      exact (base_tester_different ha nonhub hi equal).elim
    · obtain ⟨v, _, nonhub, i, hi, rfl⟩ := tester_origin addedC
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp keptD
      rw [paint_support] at equal
      exact (base_tester_different hb nonhub hi equal.symm).elim
    · obtain ⟨v, _, hv, i, hi, rfl⟩ := tester_origin addedC
      obtain ⟨w, _, hw, j, hj, rfl⟩ := tester_origin addedD
      exact same_tester hv hw hi hj equal

theorem autarkyPad_lift (k : Nat) (f : CNF Nat) (a : Nat → Bool) (model : f.eval a = true) :
    (autarkyPad k f).eval (lift (autarkyCap k) a) = true := by
  have original := (CNF.eval_eq_true_iff _ _).mp ((lift_eval (autarkyCap k) f a).trans model)
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  rcases List.mem_append.mp hc with kept | added
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp kept
    rcases pad_origin (autarkyCap k) f d hd with source | ⟨u, v, pos, increasing, rfl⟩
    · simpa only [paint_source source] using original d hd
    · rw [paint_triple k pos increasing]
      by_cases h : k < u
      · exact (Clause.eval_eq_true_iff _ _).mpr
          ⟨(0, true), by simp [h], by simp [lift, fenceSize]⟩
      · have small : u < fenceSize (autarkyCap k) := by unfold fenceSize autarkyCap; omega
        exact (Clause.eval_eq_true_iff _ _).mpr ⟨(u, true), by simp, by simp [lift, small]⟩
  · obtain ⟨v, _, _, i, hi, rfl⟩ := tester_origin added
    have bounds := pair_bounds (v := v) hi
    have small : left k v i < fenceSize (autarkyCap k) := bounds.2.1.trans bounds.2.2
    exact (Clause.eval_eq_true_iff _ _).mpr
      ⟨(left k v i, true), by simp [tester], by simp [lift, small]⟩

theorem autarkyPad_projects (k : Nat) (f : CNF Nat) (a : Nat → Bool)
    (model : (autarkyPad k f).eval a = true) : f.eval (a ∘ renamed (autarkyCap k)) = true := by
  rw [← CNF.eval_relabel]
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  have original : c ∈ pad (autarkyCap k) f := List.mem_append_left _ (List.mem_append_left _ hc)
  simpa only [paint_source hc] using (CNF.eval_eq_true_iff _ _).mp model _ (base_mem k f original)

theorem autarkyPad_sat (k : Nat) (f : CNF Nat) : (autarkyPad k f).Satisfiable ↔ f.Satisfiable := by
  exact ⟨fun ⟨a, model⟩ => ⟨a ∘ renamed (autarkyCap k), autarkyPad_projects k f a model⟩,
    fun ⟨a, model⟩ => ⟨lift (autarkyCap k) a, autarkyPad_lift k f a model⟩⟩

/-- Fix one requested bit, adjusting the auxiliary hub when an early spoke is disabled. -/
def liftPinned (k : Nat) (x : Nat → Bool) (pivot : Nat) (value : Bool) (v : Nat) : Bool :=
  if v < fenceSize (autarkyCap k) then
    if v = pivot then value
    else if v = 0 then !(decide (0 < pivot ∧ pivot ≤ k) && !value) else true
  else x (v - fenceSize (autarkyCap k))

theorem liftPinned_projects (k : Nat) (x : Nat → Bool) (v : Nat) (b : Bool) :
    liftPinned k x v b ∘ renamed (autarkyCap k) = x := by
  funext u
  have outside : ¬ renamed (autarkyCap k) u < fenceSize (autarkyCap k) := by unfold renamed; omega
  change liftPinned k x v b (renamed (autarkyCap k) u) = x u
  simp only [liftPinned,ite_eq_right outside]
  simp [renamed]

theorem liftPinned_value (k : Nat) (x : Nat → Bool) (v : Nat) (b : Bool)
    (good : v < fenceSize (autarkyCap k) ∨ x (v - fenceSize (autarkyCap k)) = b) :
    liftPinned k x v b v = b := by
  rcases good with low | h
  · simp [liftPinned,low]
  · by_cases low : v < fenceSize (autarkyCap k) <;> simp [liftPinned,low,h]

theorem autarkyPad_liftPinned (k : Nat) (f : CNF Nat) (x : Nat → Bool)
    (v : Nat) (b : Bool) (model : f.eval x = true) :
    (autarkyPad k f).eval (liftPinned k x v b) = true := by
  let y := liftPinned k x v b
  let cap := autarkyCap k
  have aux (a : Nat) (positive : 0 < a) (small : a < fenceSize cap) (away : a ≠ v) :
      y a = true := by simp [y,cap,liftPinned,small,away,show a ≠ 0 by omega]
  have padded (a z : Nat) (positive : 0 < a) (ordered : a < z) (small : a < fenceSize cap) :
      (paintHub k (triple a z)).eval y = true := by
    rw [paint_triple k positive ordered]
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases eq : a = v
    · subst v
      cases b
      · have hub : 0 < fenceSize (autarkyCap k) := by simp [fenceSize]
        have nonzero : 0 ≠ a := by omega
        refine ⟨(0,decide (k < a)),by simp,?_⟩
        by_cases h : k < a
        · simp [y,liftPinned,hub,nonzero,positive,h,show ¬ a ≤ k by omega]
        · simp [y,liftPinned,hub,nonzero,positive,h,show a ≤ k by omega]
      · exact ⟨(a,true),by simp,liftPinned_value k x a true (Or.inl small)⟩
    · exact ⟨(a,true),by simp,aux a positive small eq⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with before | after
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp before
    rcases List.mem_append.mp hq with orig | far
    · rcases List.mem_append.mp orig with source | links
      · rw [paint_source source]
        have good : (f.relabel (renamed cap)).eval y = true := by
          rw [CNF.eval_relabel,liftPinned_projects]
          exact model
        exact (CNF.eval_eq_true_iff ..).mp good q source
      · obtain ⟨u,_,hit⟩ := List.mem_flatMap.mp links
        obtain ⟨a,hp,hs,rfl⟩ := spokes_origin cap u q hit
        exact padded a _ hp (by unfold renamed; omega) hs
    · obtain ⟨a,z,hp,haz,hz,rfl⟩ := fence_origin cap q far
      exact padded a z hp haz (haz.trans hz)
  · obtain ⟨u,_,_,i,hi,rfl⟩ := tester_origin after
    have bounds := pair_bounds (v := u) hi
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases same : left k u i = v
    · exact ⟨(right k u i,true),by simp [tester],
        aux _ (by omega) bounds.2.2 (by omega)⟩
    · exact ⟨(left k u i,true),by simp [tester],aux _ bounds.1 (bounds.2.1.trans bounds.2.2) same⟩

theorem autarkyPad_fixed (k limit : Nat) (allowed : limit ≤ autarkyCap k) (f : CNF Nat)
    (shape : DistinctThree f) : JointFixed limit (autarkyPad k f) := by
  have newShape := autarkyPad_shape k f shape
  have retains := autarkyPad_retains k f
  exact ⟨newShape, retained_anchor_fixed _ limit allowed f _ retains,
    retained_degree_fixed _ limit allowed f _ retains (fun c hc => (newShape.1 c hc).1.le),
    SupportBlindReduction.projection_fixed_of_distinct _
      (SupportBlindReduction.finiteView_shape _ newShape)⟩

/-- The larger assignment to all fence variables still removes the padding. -/
theorem autarkyPad_fence_autarky (k : Nat) (f : CNF Nat) :
    Autarky (autarkyPad k f) (Finset.range (fenceSize (autarkyCap k))) (fun _ => true) := by
  intro c hc touched
  rcases List.mem_append.mp hc with kept | added
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp kept
    rcases pad_origin (autarkyCap k) f d hd with source | ⟨u, v, pos, ordered, rfl⟩
    · obtain ⟨l, lit, small⟩ := touched
      rw [paint_source source] at lit
      exact (source_excludes_aux source (Finset.mem_range.mp small)
        (support_mem.mpr ⟨l, lit, rfl⟩)).elim
    · rw [paint_triple k pos ordered]
      by_cases h : k < u
      · exact ⟨(0, true), by simp [h], by simp [fenceSize], rfl⟩
      · refine ⟨(u, true), by simp, Finset.mem_range.mpr ?_, rfl⟩
        unfold fenceSize autarkyCap
        omega
  · obtain ⟨v, _, _, i, hi, rfl⟩ := tester_origin added
    have bounds := pair_bounds (v := v) hi
    exact ⟨(left k v i, true), by simp [tester], Finset.mem_range.mpr (bounds.2.1.trans bounds.2.2), rfl⟩

theorem autarkyPad_fence_found (k : Nat) (f : CNF Nat) :
    Finset.range (fenceSize (autarkyCap k)) ⊆ greatestAutarky (autarkyPad k f) (fun _ => true) := by
  apply greatest_contains (autarkyPad_fence_autarky k f)
  intro v within
  have before := aux_used (autarkyCap k) f (Finset.mem_range.mp within)
  exact List.mem_toFinset.mpr (((autarkyPad_retains k f).names_eq v).mpr before)

/-- Filtering off rows with auxiliary names leaves the source list in its original order. -/
theorem autarkyPad_filter_source (k : Nat) (f : CNF Nat) :
    (autarkyPad k f).filter (fun r => r.all (fun l => decide (fenceSize (autarkyCap k) ≤ l.1))) =
      f.relabel (renamed (autarkyCap k)) := by
  let cap := autarkyCap k
  let source := f.relabel (renamed cap)
  let links := f.distinctVars.flatMap (spokes cap)
  let tests := ((pad cap f).distinctVars.filter (fun v => v != 0)).flatMap (testerRows k)
  let keep (r : Clause Nat) := r.all (fun l => decide (fenceSize cap ≤ l.1))
  have mapped : source.map (paintHub k) = source := by
    calc
      _ = source.map id := List.map_inj_left.mpr (fun _ hr => paint_source hr)
      _ = source := List.map_id _
  have onlySource : source.filter keep = source := List.filter_eq_self.mpr (by
    intro r hr
    apply List.all_eq_true.mpr
    intro l hl
    exact decide_eq_true (Nat.le_of_not_gt (fun small =>
      source_excludes_aux hr small (support_mem.mpr ⟨l,hl,rfl⟩))))
  have auxiliary (r : Clause Nat) (lit : 0 ∈ support r) : keep r = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    obtain ⟨l,hl,name⟩ := support_mem.mp lit
    have selected := of_decide_eq_true (List.all_eq_true.mp kept l hl)
    rw [name] at selected
    simp [fenceSize] at selected
  have fenceGone : ((fence cap).map (paintHub k)).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨a,b,_,_,_,rfl⟩ := fence_origin cap p hp
    simp [auxiliary (paintHub k (triple a b)) (by simp [paint_support,triple,support_triple])]
  have linksGone : (links.map (paintHub k)).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hp
    obtain ⟨a,_,_,rfl⟩ := spokes_origin cap v p hv
    simp [auxiliary (paintHub k (triple a (renamed cap v)))
      (by simp [paint_support,triple,support_triple])]
  have testsGone : tests.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,_,_,i,hi,rfl⟩ := tester_origin hr
    intro kept
    have bounds := pair_bounds (v := v) hi
    have impossible : fenceSize cap ≤ left k v i :=
      of_decide_eq_true (List.all_eq_true.mp kept (left k v i,true) (by simp [tester]))
    exact (not_lt_of_ge impossible) (bounds.2.1.trans bounds.2.2)
  change ((((source ++ links) ++ fence cap).map (paintHub k)) ++ tests).filter keep = source
  simp only [List.map_append,List.filter_append,mapped,onlySource,linksGone,fenceGone,testsGone,List.append_nil]

private abbrev encLit := encPair encNat encBool
private abbrev encCl := encList encLit
private abbrev encKV := encPair encUnary encNat

private theorem clearHub_poly : ComputableInPolyTime clearHub encLit encLit := by
  have name := fst encNat encBool
  exact name.prod (bool_and' (snd encNat encBool) (bne name (const 0)))

private theorem near_poly :
    ComputableInPolyTime (fun p : Nat × Literal Nat => near p.1 p.2) (encPair encUnary encLit) encBool := by
  have name := (snd encUnary encLit).fst'
  have threshold := unary_to_binary.comp (fst encUnary encLit)
  exact bool_and' (bne name (const 0)) (binary_le' name threshold)

private theorem paintHub_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => paintHub p.1 p.2) (encPair encUnary encCl) encCl := by
  have row := snd encUnary encCl
  have flag := anyWith near_poly (fst encUnary encCl) row
  exact flag.ite ((map clearHub_poly).comp row) row

private theorem base_poly :
    ComputableInPolyTime (fun p : Nat × Nat => base p.1 p.2) encKV encNat := by
  have label := snd encUnary encNat
  have four := binary_mul' (const 4) (unary_to_binary.comp (fst encUnary encNat))
  exact ite_decide (decide_or (decide_eq' label (const 0)) (binary_lt' four label)) (const 0) four

private theorem tester_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => tester p.1.1 p.1.2 p.2)
      (encPair encKV encUnary) encCl := by
  have params := fst encKV encUnary
  have k := unary_to_binary.comp params.fst'
  have i := unary_to_binary.comp (snd encKV encUnary)
  have bottom := base_poly.comp params
  have firstName := binary_add' (binary_add' bottom i) (const 1)
  have secondName := binary_add' (binary_add' bottom (binary_add' (binary_mul' (const 2) k) i)) (const 1)
  have firstLit := params.snd'.prod (binary_le' k i)
  have secondLit := firstName.prod (const (encOut := encBool) true)
  have thirdLit := secondName.prod (const (encOut := encBool) true)
  have program := cons' firstLit (cons' secondLit (cons' thirdLit (const (encOut := encCl) [])))
  exact program.of_enc_eq (fun _ => rfl)

private theorem testerRows_poly :
    ComputableInPolyTime (fun p : Nat × Nat => testerRows p.1 p.2) encKV encCNF := by
  have indices := ComputableInPolyTime.range.comp (unary_mul' (const 2) (fst encUnary encNat))
  have program := mapWith tester_poly id' indices
  exact program.of_enc_eq (fun _ => rfl)

private theorem addTests_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => addTests p.1 p.2) (encPair encUnary encCNF) encCNF := by
  have parameter := fst encUnary encCNF
  have formula := snd encUnary encCNF
  have select : ComputableInPolyTime (List.filter (fun v : Nat => v != 0))
      (encList encNat) (encList encNat) := filter (bne id' (const 0))
  have names := select.comp ((CNF.computableInPolyTime_distinctVars encNat).comp formula)
  exact listAppend' (mapWith paintHub_poly parameter formula) (flatMapWith testerRows_poly parameter names)

theorem autarkyPad_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => autarkyPad p.1 p.2) (encPair encUnary encCNF) encCNF := by
  have parameter := fst encUnary encCNF
  have cap : ComputableInPolyTime autarkyCap encUnary encUnary := unary_mul' (const 8) id'
  have original := pad_uniform_poly.comp ((cap.comp parameter).prod (snd encUnary encCNF))
  exact addTests_poly.comp (parameter.prod original)

private theorem addTests_size (k : Nat) (g : CNF Nat) :
    (addTests k g).length ≤ g.length + g.numVars * (2 * k) := by
  have rows (names : List Nat) : (names.flatMap (testerRows k)).length = names.length * (2 * k) := by
    induction names with
    | nil => simp
    | cons v rest ih => simp [testerRows, ih, Nat.succ_mul, Nat.add_comm]
  have names : (g.distinctVars.filter (fun v => v != 0)).length ≤ g.numVars :=
    g.length_distinctVars ▸ List.length_filter_le ..
  simp only [addTests, List.length_append, List.length_map, rows]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ names) _

private theorem pad_vars_le (cap : Nat) (f : CNF Nat) :
    (pad cap f).numVars ≤ fenceSize cap + f.numVars := by
  have sub : (pad cap f).vars.toFinset ⊆
      Finset.range (fenceSize cap) ∪ f.vars.toFinset.image (renamed cap) := by
    intro v present
    rcases name_origin cap f v (List.mem_toFinset.mp present) with new | ⟨w, hw, same⟩
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr new)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, same.symm⟩)
  change _ ≤ fenceSize cap + f.vars.toFinset.card
  calc
    _ ≤ (Finset.range (fenceSize cap) ∪ f.vars.toFinset.image (renamed cap)).card := Finset.card_le_card sub
    _ ≤ _ := by
      simpa only [Finset.card_range, Finset.card_image_of_injective _ (renamed_injective cap)] using
        Finset.card_union_le (Finset.range (fenceSize cap)) (f.vars.toFinset.image (renamed cap))

private def parameter (f : CNF Nat) : Nat := f.length + 32

def logAutarkyPad (f : CNF Nat) : CNF Nat := autarkyPad (parameter f) f

private theorem logAutarkyPad_size (f : CNF Nat) (shape : DistinctThree f) :
    (logAutarkyPad f).length ≤ 140 * (parameter f) ^ 2 := by
  let k := parameter f
  let cap := autarkyCap k
  let g := pad cap f
  have sourceSize : f.length ≤ k := by simp [k, parameter]
  have kLarge : 10 ≤ k := by unfold k parameter; omega
  have qBound : fenceSize cap ≤ 9 * k := by unfold fenceSize cap autarkyCap; omega
  have names := (CNF.numVars_le_mul_length (fun c hc => (shape.1 c hc).1.le)).trans
    (Nat.mul_le_mul_left 3 sourceSize)
  have gSize : g.length ≤ 109 * k * k := by
    dsimp only [g]
    rw [pad_clause_count]
    calc
      _ ≤ k + (3 * k) * (9 * k) + (9 * k) * (9 * k) :=
        Nat.add_le_add (Nat.add_le_add sourceSize (Nat.mul_le_mul names ((Nat.sub_le _ 1).trans qBound)))
          ((fence_length_le cap).trans (Nat.mul_le_mul qBound qBound))
      _ ≤ k * k + (3 * k) * (9 * k) + (9 * k) * (9 * k) := by
        have positive : 0 < k := by omega
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_mul_of_pos_right k positive) _) _
      _ = _ := by ring
  have gNames : g.numVars ≤ 12 * k := by
    have upper := (pad_vars_le cap f).trans (Nat.add_le_add qBound names)
    change g.numVars ≤ _ at upper
    omega
  change (addTests k g).length ≤ 140 * k ^ 2
  calc
    _ ≤ g.length + g.numVars * (2 * k) := addTests_size k g
    _ ≤ 109 * k * k + (12 * k) * (2 * k) := Nat.add_le_add gSize (Nat.mul_le_mul_right _ gNames)
    _ = 133 * k ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem square_fits (m : Nat) : 140 * (m + 32) ^ 2 ≤ 2 ^ (m + 32) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have doubles : 140 * (m + 1 + 32) ^ 2 ≤ (140 * (m + 32) ^ 2) * 2 := by
      nlinarith [Nat.zero_le (m * m)]
    calc
      _ ≤ (140 * (m + 32) ^ 2) * 2 := doubles
      _ ≤ 2 ^ (m + 32) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 ^ (m + 32 + 1) := (Nat.pow_succ 2 (m + 32)).symm
      _ = _ := by congr 1

theorem autarky_output_cap (f : CNF Nat) (shape : DistinctThree f) :
    (logAutarkyPad f).length.log2 ≤ parameter f := by
  have size := (logAutarkyPad_size f shape).trans (square_fits f.length)
  by_cases empty : (logAutarkyPad f).length = 0
  · simp [empty]
  have strict : (logAutarkyPad f).length < 2 ^ (parameter f + 1) := by
    rw [Nat.pow_succ]
    have positive : 0 < 2 ^ parameter f := Nat.pow_pos (by decide)
    change _ ≤ 2 ^ parameter f at size
    omega
  exact Nat.le_of_lt_succ ((Nat.log2_lt empty).mpr strict)

theorem logAutarkyPad_poly : ComputableInPolyTime logAutarkyPad encCNF encCNF := by
  have count : ComputableInPolyTime parameter encCNF encUnary := unary_add' (length_list encCl) (const 32)
  exact autarkyPad_poly.comp (count.prod id')

def logAutarkyReduce (f : CNF Nat) : CNF Nat := logAutarkyPad (SupportBlindReduction.reduceThreeSAT f)

theorem logAutarkyReduce_poly : ComputableInPolyTime logAutarkyReduce encCNF encCNF :=
  logAutarkyPad_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem logAutarkyReduce_correct (f : CNF Nat) : (logAutarkyReduce f).Satisfiable ↔ f ∈ ThreeSAT :=
  (autarkyPad_sat _ (SupportBlindReduction.reduceThreeSAT f)).trans
    ((pad_sat _ (SupportBlindReduction.reduceThreeSAT f)).symm.trans (logReduce_correct f))

/-- The guaranteed minimum width grows at least as the square root of the clause count. -/
theorem logAutarkyReduce_width (f : CNF Nat) (assigned : Finset Nat) (value : Nat → Bool)
    (sub : assigned ⊆ (logAutarkyReduce f).vars.toFinset) (nonempty : assigned.Nonempty)
    (safe : Autarky (logAutarkyReduce f) assigned value) :
    (logAutarkyReduce f).length < 140 * assigned.card ^ 2 := by
  let source := SupportBlindReduction.reduceThreeSAT f
  have size := logAutarkyPad_size source (SupportBlindReduction.reduceThreeSAT_shape f)
  have lower := autarkyPad_no_small (parameter source) source assigned value sub nonempty safe
  have square : (parameter source) ^ 2 < assigned.card ^ 2 := by
    exact Nat.pow_lt_pow_left lower (by decide)
  exact size.trans_lt (Nat.mul_lt_mul_of_pos_left square (by decide))

def AutarkyLogJointFixed (f : CNF Nat) : Prop := LogJointFixed f ∧ NoSmallAutarky f f.length.log2

theorem logAutarkyReduce_promise (f : CNF Nat) : AutarkyLogJointFixed (logAutarkyReduce f) := by
  let source := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have enough := autarky_output_cap source shape
  have scope : parameter source ≤ autarkyCap (parameter source) := by unfold autarkyCap; omega
  refine ⟨autarkyPad_fixed _ _ (enough.trans scope) source shape, ?_⟩
  intro assigned value sub nonempty safe
  exact lt_of_le_of_lt enough (autarkyPad_no_small _ source assigned value sub nonempty safe)

def AutarkyLogFixedSAT : Set (CNF Nat) := {f | AutarkyLogJointFixed f ∧ f.Satisfiable}

theorem autarky_log_fixed_npHard : NPHard encCNF AutarkyLogFixedSAT := by
  have reduction : PolyTimeReducible encCNF encCNF ThreeSAT AutarkyLogFixedSAT := by
    refine ⟨logAutarkyReduce, logAutarkyReduce_poly, fun f => ?_⟩
    exact ⟨fun member => ⟨logAutarkyReduce_promise f, (logAutarkyReduce_correct f).mpr member⟩,
      fun member => (logAutarkyReduce_correct f).mp member.2⟩
  exact ThreeSAT_npHard.trans reduction

abbrev AutarkyLogInput := {f : CNF Nat // AutarkyLogJointFixed f}

def encAutarkyLog : AutarkyLogInput ↪ List Bool :=
  (Function.Embedding.subtype AutarkyLogJointFixed).trans encCNF

theorem P_eq_NP_of_autarky_log_solver (solver : AutarkyLogInput → Bool)
    (runtime : ComputableInPolyTime solver encAutarkyLog encBool)
    (correct : ∀ x, solver x = true ↔ x.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let toFixed (f : CNF Nat) : AutarkyLogInput := ⟨logAutarkyReduce f, logAutarkyReduce_promise f⟩
  have steps : ComputableInPolyTime toFixed encCNF encAutarkyLog := logAutarkyReduce_poly.of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ toFixed) (runtime.comp steps) _ enc
  intro f
  exact (correct (toFixed f)).trans (logAutarkyReduce_correct f)

end ScopePadding

#print axioms ScopePadding.autarkyPad_retains
#print axioms ScopePadding.autarkyPad_hub_link_iff
#print axioms ScopePadding.autarkyPad_no_small
#print axioms ScopePadding.autarkyPad_sat
#print axioms ScopePadding.autarkyPad_fixed
#print axioms ScopePadding.autarkyPad_fence_autarky
#print axioms ScopePadding.autarkyPad_fence_found
#print axioms ScopePadding.logAutarkyReduce_width
#print axioms ScopePadding.autarky_log_fixed_npHard
#print axioms ScopePadding.P_eq_NP_of_autarky_log_solver
