import ScopeIncidence
import LogScopeHardness

/-! Preserve the incidence obstruction while giving each occurring variable both signs. -/
namespace ScopePadding

open Cslib Cslib.Complexity Cslib.Logic.PL Finset DistinctSupports SupportBlindRecovery
open Turing.MultiTapeTM ComputableInPolyTime

private def flipHub (c : Clause Nat) : Clause Nat :=
  if c = triple 1 2 then [(0, false), (1, true), (2, true)] else c

private def negativeRow (v : Nat) : Clause Nat :=
  if v ≤ 2 then [(v, false), (3, true), (4, true)] else [(v, false), (1, true), (2, true)]

private def addSigns (g : CNF Nat) : CNF Nat :=
  g.map flipHub ++ (g.distinctVars.filter (fun v => v != 0)).map negativeRow

def signedPad (cap : Nat) (f : CNF Nat) : CNF Nat := addSigns (pad cap f)

private theorem flipHub_support (c : Clause Nat) : support (flipHub c) = support c := by
  by_cases h : c = triple 1 2
  · simp [flipHub, h, triple, support_triple]
  · simp [flipHub, h]

private theorem flipHub_length (c : Clause Nat) : (flipHub c).length = c.length := by
  by_cases h : c = triple 1 2
  · simp [flipHub, h, triple]
  · simp [flipHub, h]

private theorem flipHub_preserves_positive {v : Nat} (nonhub : v ≠ 0) {c : Clause Nat}
    (lit : (v, true) ∈ c) : (v, true) ∈ flipHub c := by
  by_cases h : c = triple 1 2
  · simpa [flipHub, h, triple, nonhub] using lit
  · simpa [flipHub, h] using lit

theorem vars_iff_support {v : Nat} {g : CNF Nat} :
    v ∈ g.vars ↔ ∃ c ∈ g, v ∈ support c := by
  constructor
  · intro hv
    obtain ⟨c, hc, s, lit⟩ := CNF.mem_vars.mp hv
    exact ⟨c, hc, support_mem.mpr ⟨(v, s), lit, rfl⟩⟩
  · rintro ⟨c, hc, hv⟩
    obtain ⟨⟨w, s⟩, lit, rfl⟩ := support_mem.mp hv
    exact CNF.mem_vars.mpr ⟨c, hc, s, lit⟩

theorem aux_used (cap : Nat) (f : CNF Nat) {v : Nat} (within : v < fenceSize cap) :
    v ∈ (pad cap f).vars := by
  obtain ⟨c, hc, _, lit⟩ := incident_aux cap f 0 (hub_pure cap f).1 v within
  exact CNF.mem_vars.mpr ⟨c, hc, true, lit⟩

private theorem group_support (v : Nat) :
    support (negativeRow v) = if v ≤ 2 then {v, 3, 4} else {v, 1, 2} := by
  by_cases h : v ≤ 2 <;> simp [negativeRow, h, support_triple]

theorem signedPad_retains (cap : Nat) (f : CNF Nat) :
    RetainsIncidence (pad cap f) (signedPad cap f) := by
  constructor
  · intro c hc
    exact ⟨flipHub c, List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), flipHub_support c⟩
  intro v hv
  obtain ⟨c, hc, has⟩ := vars_iff_support.mp hv
  rcases List.mem_append.mp hc with base | extra
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp base
    exact vars_iff_support.mpr ⟨d, hd, flipHub_support d ▸ has⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp extra
    have old := CNF.mem_distinctVars.mp (List.mem_filter.mp hw).1
    have other (j : Nat) (small : j ≤ 4) : j ∈ (pad cap f).vars :=
      aux_used cap f (by unfold fenceSize; omega)
    by_cases low : w ≤ 2
    · simp only [group_support, low, ite_true, Finset.mem_insert, Finset.mem_singleton] at has
      rcases has with rfl | rfl | rfl
      · exact old
      · exact other 3 (by decide)
      · exact other 4 (by decide)
    · simp only [group_support, low, ite_false, Finset.mem_insert, Finset.mem_singleton] at has
      rcases has with rfl | rfl | rfl
      · exact old
      · exact other 1 (by decide)
      · exact other 2 (by decide)

private theorem source_label {cap : Nat} {f : CNF Nat} {c : Clause Nat}
    (fromSource : c ∈ f.relabel (renamed cap)) {v : Nat} (seen : v ∈ support c) :
    ∃ w ∈ f.vars, v = renamed cap w := by
  have inShift : v ∈ (f.relabel (renamed cap)).vars := vars_iff_support.mpr ⟨c, fromSource, seen⟩
  rw [CNF.vars_relabel] at inShift
  obtain ⟨w, hw, same⟩ := List.mem_map.mp inShift
  exact ⟨w, hw, same.symm⟩

theorem source_excludes_aux {cap : Nat} {f : CNF Nat} {c : Clause Nat}
    (fromSource : c ∈ f.relabel (renamed cap)) {v : Nat} (small : v < fenceSize cap) :
    v ∉ support c := by
  intro has
  obtain ⟨w, _, equal⟩ := source_label fromSource has
  unfold renamed at equal
  omega

private theorem source_unchanged {cap : Nat} {f : CNF Nat} {c : Clause Nat}
    (fromSource : c ∈ f.relabel (renamed cap)) : flipHub c = c := by
  have lacks := source_excludes_aux fromSource (v := 0) (by simp [fenceSize])
  have different : c ≠ triple 1 2 := fun eq => lacks (by simp [eq, triple, support_triple])
  simp [flipHub, different]

private theorem negativeRow_shape (v : Nat) :
    (negativeRow v).length = 3 ∧ (support (negativeRow v)).card = 3 := by
  by_cases h : v ≤ 2
  · have h3 : v ≠ 3 := by omega
    have h4 : v ≠ 4 := by omega
    simp [negativeRow, h, support_triple, h3, h4]
  · have h1 : v ≠ 1 := by omega
    have h2 : v ≠ 2 := by omega
    simp [negativeRow, h, support_triple, h1, h2]

private theorem negativeRow_support_injective : Function.Injective (support ∘ negativeRow) := by
  intro v w same
  change support (negativeRow v) = support (negativeRow w) at same
  have vUsed : v ∈ support (negativeRow v) := by
    by_cases low : v ≤ 2 <;> simp [group_support, low]
  have seen : v ∈ support (negativeRow w) := same ▸ vUsed
  by_cases lowV : v ≤ 2 <;> by_cases lowW : w ≤ 2
  · simp only [group_support, lowW, ite_true, Finset.mem_insert, Finset.mem_singleton] at seen
    omega
  · have a : 3 ∈ support (negativeRow w) := same ▸ (by simp [group_support, lowV])
    have b : 4 ∈ support (negativeRow w) := same ▸ (by simp [group_support, lowV])
    simp [group_support, lowW] at a b
    omega
  · have a : 3 ∈ support (negativeRow v) := same.symm ▸ (by simp [group_support, lowW])
    have b : 4 ∈ support (negativeRow v) := same.symm ▸ (by simp [group_support, lowW])
    simp [group_support, lowV] at a b
    omega
  · simp only [group_support, lowW, ite_false, Finset.mem_insert, Finset.mem_singleton] at seen
    omega

private theorem negative_support_diff (cap : Nat) (f : CNF Nat) {c : Clause Nat}
    (hc : c ∈ pad cap f) {v : Nat} (nonhub : v ≠ 0) :
    support c ≠ support (negativeRow v) := by
  intro same
  rcases pad_origin cap f c hc with source | ⟨a, b, _, _, rfl⟩
  · by_cases low : v ≤ 2
    · exact source_excludes_aux source (v := 3) (by simp [fenceSize])
        (same.symm ▸ (by simp [group_support, low] : 3 ∈ support (negativeRow v)))
    · exact source_excludes_aux source (v := 1) (by simp [fenceSize])
        (same.symm ▸ (by simp [group_support, low] : 1 ∈ support (negativeRow v)))
  · have seen : 0 ∈ support (negativeRow v) := same ▸ (by simp [triple, support_triple])
    by_cases low : v ≤ 2 <;> simp [group_support, low, eq_comm, nonhub] at seen

theorem signedPad_shape (cap : Nat) (f : CNF Nat) (shape : DistinctThree f) :
    DistinctThree (signedPad cap f) := by
  have padded := pad_shape cap f shape
  constructor
  · intro c hc
    rcases List.mem_append.mp hc with base | extra
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp base
      simpa only [flipHub_length, flipHub_support] using padded.1 d hd
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp extra
      exact negativeRow_shape v
  · intro c hc d hd equal
    rcases List.mem_append.mp hc with baseC | extraC <;>
      rcases List.mem_append.mp hd with baseD | extraD
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp baseC
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp baseD
      rw [flipHub_support, flipHub_support] at equal
      rw [padded.2 a ha b hb equal]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp baseC
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp extraD
      rw [flipHub_support] at equal
      exact (negative_support_diff cap f ha (by simpa using (List.mem_filter.mp hv).2) equal).elim
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp extraC
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp baseD
      rw [flipHub_support] at equal
      exact (negative_support_diff cap f hb (by simpa using (List.mem_filter.mp hv).2) equal.symm).elim
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp extraC
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp extraD
      exact congrArg negativeRow (negativeRow_support_injective equal)

theorem signedPad_lift (cap : Nat) (f : CNF Nat) (a : Nat → Bool) (source : f.eval a = true) :
    (signedPad cap f).eval (lift cap a) = true := by
  have original : (pad cap f).eval (lift cap a) = true := (lift_eval cap f a).trans source
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  rcases List.mem_append.mp hc with base | added
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp base
    by_cases changed : d = triple 1 2
    · exact (Clause.eval_eq_true_iff _ _).mpr
        ⟨(1, true), by simp [flipHub, changed], by simp [lift, fenceSize]⟩
    · simpa [flipHub, changed] using (CNF.eval_eq_true_iff _ _).mp original d hd
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp added
    by_cases low : v ≤ 2
    · exact (Clause.eval_eq_true_iff _ _).mpr
        ⟨(3, true), by simp [negativeRow, low], by simp [lift, fenceSize]⟩
    · exact (Clause.eval_eq_true_iff _ _).mpr
        ⟨(1, true), by simp [negativeRow, low], by simp [lift, fenceSize]⟩

theorem signedPad_projects (cap : Nat) (f : CNF Nat) (a : Nat → Bool)
    (model : (signedPad cap f).eval a = true) : f.eval (a ∘ renamed cap) = true := by
  rw [← CNF.eval_relabel]
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro c hc
  have orig : c ∈ pad cap f := List.mem_append_left _ (List.mem_append_left _ hc)
  have changed : flipHub c ∈ signedPad cap f := List.mem_append_left _ (List.mem_map.mpr ⟨c, orig, rfl⟩)
  simpa only [source_unchanged hc] using (CNF.eval_eq_true_iff _ _).mp model (flipHub c) changed

theorem signedPad_sat (cap : Nat) (f : CNF Nat) : (signedPad cap f).Satisfiable ↔ f.Satisfiable := by
  exact ⟨fun ⟨a, model⟩ => ⟨a ∘ renamed cap, signedPad_projects cap f a model⟩,
    fun ⟨a, model⟩ => ⟨lift cap a, signedPad_lift cap f a model⟩⟩

private theorem base_mem (cap : Nat) (f : CNF Nat) {c : Clause Nat} (hc : c ∈ pad cap f) :
    flipHub c ∈ signedPad cap f :=
  List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

private theorem padding_positive (cap : Nat) (f : CNF Nat) {v : Nat} (hv : v ∈ (pad cap f).vars) :
    ∃ c ∈ pad cap f, (v, true) ∈ c := by
  obtain ⟨c, hc, seen⟩ := vars_iff_support.mp hv
  rcases pad_origin cap f c hc with fromSource | ⟨u, w, _, _, rfl⟩
  · obtain ⟨name, hn, rfl⟩ := source_label fromSource seen
    have atOne : triple 1 (renamed cap name) ∈ spokes cap name :=
      spokes_mem cap name 1 (by decide) (by simp [fenceSize])
    have inList : triple 1 (renamed cap name) ∈ f.distinctVars.flatMap (spokes cap) :=
      List.mem_flatMap.mpr ⟨name, CNF.mem_distinctVars.mpr hn, atOne⟩
    exact ⟨_, List.mem_append_left _ (List.mem_append_right _ inList), by simp [triple]⟩
  · exact ⟨_, hc, by simpa [triple, support_triple] using seen⟩

/-- Pure-literal elimination has no eligible name in the modified formula. -/
theorem signedPad_both_signs (cap : Nat) (f : CNF Nat) {v : Nat} (used : v ∈ (signedPad cap f).vars)
    (sign : Bool) : ∃ c ∈ signedPad cap f, (v, sign) ∈ c := by
  have original := (signedPad_retains cap f).names_included used
  by_cases hub : v = 0
  · subst v
    cases sign
    · have special : triple 1 2 ∈ pad cap f :=
        List.mem_append_right _ (fence_mem cap 1 2 (by decide) (by decide) (by simp [fenceSize]))
      exact ⟨_, base_mem cap f special, by simp [flipHub]⟩
    · have other : triple 1 3 ∈ pad cap f :=
        List.mem_append_right _ (fence_mem cap 1 3 (by decide) (by decide) (by simp [fenceSize]))
      exact ⟨_, base_mem cap f other, by simp [flipHub, triple]⟩
  · cases sign
    · have listed : v ∈ (pad cap f).distinctVars.filter (fun v => v != 0) :=
        List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr original, by simp [hub]⟩
      refine ⟨negativeRow v, List.mem_append_right _ (List.mem_map.mpr ⟨v, listed, rfl⟩), ?_⟩
      by_cases h : v ≤ 2 <;> simp [negativeRow, h]
    · obtain ⟨c, hc, lit⟩ := padding_positive cap f original
      exact ⟨_, base_mem cap f hc, flipHub_preserves_positive hub lit⟩

def setThree (v : Nat) : Option Bool :=
  if v = 0 ∨ v = 1 ∨ v = 3 then some true else none

/-- Three auxiliary settings satisfy every added clause and leave every source row unchanged. -/
theorem signedPad_recovers (cap : Nat) (f : CNF Nat) :
    (signedPad cap f).restrictBy setThree = f.relabel (renamed cap) := by
  let source := f.relabel (renamed cap)
  let keep : Clause Nat → Bool := fun c => decide (∀ l ∈ c, setThree l.1 ≠ some l.2)
  have noAux (c : Clause Nat) (hc : c ∈ source) (l : Literal Nat) (hl : l ∈ c) :
      setThree l.1 = none := by
    have used : l.1 ∈ support c := support_mem.mpr ⟨l, hl, rfl⟩
    obtain ⟨v, _, same⟩ := source_label hc used
    unfold renamed fenceSize at same
    simp [setThree, show l.1 ≠ 0 by omega, show l.1 ≠ 1 by omega, show l.1 ≠ 3 by omega]
  have mapSource : source.map flipHub = source := by
    calc
      _ = source.map id := List.map_inj_left.mpr (fun c hc => source_unchanged hc)
      _ = source := List.map_id source
  have keepSource : source.filter keep = source := List.filter_eq_self.mpr (by
    intro c hc
    exact decide_eq_true fun l hl => by simp [noAux c hc l hl])
  have drop (rows : CNF Nat) (fixed : ∀ c ∈ rows, ∃ l ∈ c, setThree l.1 = some l.2) :
      rows.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc kept
    obtain ⟨l, hl, satisfied⟩ := fixed c hc
    exact (of_decide_eq_true kept) l hl satisfied
  have dropTriples (rows : CNF Nat) (generated : ∀ c ∈ rows, ∃ a b, c = triple a b) :
      (rows.map flipHub).filter keep = [] := by
    apply drop
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    by_cases changed : d = triple 1 2
    · exact ⟨(1, true), by simp [flipHub, changed], by simp [setThree]⟩
    · obtain ⟨a, b, eq⟩ := generated d hd
      have same : flipHub d = d := by simp [flipHub, changed]
      exact ⟨(0, true), by rw [same, eq]; simp [triple], by simp [setThree]⟩
  have dropSpokes : ((f.distinctVars.flatMap (spokes cap)).map flipHub).filter keep = [] :=
    dropTriples _ (by
      intro c hc
      obtain ⟨v, _, used⟩ := List.mem_flatMap.mp hc
      obtain ⟨a, _, _, eq⟩ := spokes_origin cap v c used
      exact ⟨a, renamed cap v, eq⟩)
  have dropFence : ((fence cap).map flipHub).filter keep = [] := dropTriples _ (by
    intro c hc
    obtain ⟨a, b, _, _, _, eq⟩ := fence_origin cap c hc
    exact ⟨a, b, eq⟩)
  let added := ((pad cap f).distinctVars.filter (fun v => v != 0)).map negativeRow
  have dropExtra : added.filter keep = [] := drop _ (by
    intro c hc
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    by_cases low : v ≤ 2
    · exact ⟨(3, true), by simp [negativeRow, low], by simp [setThree]⟩
    · exact ⟨(1, true), by simp [negativeRow, low], by simp [setThree]⟩)
  change ((((source ++ f.distinctVars.flatMap (spokes cap)) ++ fence cap).map flipHub ++ added).filter keep).map
    (List.filter fun l => decide (setThree l.1 = none)) = source
  rw [List.map_append, List.map_append, List.filter_append, List.filter_append, List.filter_append,
    mapSource, keepSource, dropSpokes, dropFence, dropExtra, List.append_nil, List.append_nil, List.append_nil]
  calc
    _ = source.map id := List.map_inj_left.mpr (by
      intro c hc
      exact List.filter_eq_self.mpr fun l hl => decide_eq_true (noAux c hc l hl))
    _ = source := List.map_id source

theorem signedPad_fixed (cap limit : Nat) (allowed : limit ≤ cap) (f : CNF Nat)
    (shape : DistinctThree f) : JointFixed limit (signedPad cap f) := by
  have newShape := signedPad_shape cap f shape
  have retains := signedPad_retains cap f
  exact ⟨newShape, retained_anchor_fixed cap limit allowed f _ retains,
    retained_degree_fixed cap limit allowed f _ retains (fun c hc => (newShape.1 c hc).1.le),
    SupportBlindReduction.projection_fixed_of_distinct _
      (SupportBlindReduction.finiteView_shape _ newShape)⟩

private abbrev encCl := encList (encPair encNat encBool)

private theorem flipHub_poly : ComputableInPolyTime flipHub encCl encCl := by
  unfold flipHub
  exact ite_decide (decide_eq' id' (const (triple 1 2)))
    (const [(0, false), (1, true), (2, true)]) id'

private theorem negativeRow_poly : ComputableInPolyTime negativeRow encNat encCl := by
  unfold negativeRow
  have first : ComputableInPolyTime (fun v : Nat => (v, false)) encNat (encPair encNat encBool) :=
    id'.prod (const false)
  exact ite_decide (binary_le' id' (const 2))
    (cons' first (const [(3, true), (4, true)]))
    (cons' first (const [(1, true), (2, true)]))

private theorem addSigns_poly : ComputableInPolyTime addSigns encCNF encCNF := by
  have select : ComputableInPolyTime (List.filter (fun v : Nat => v != 0))
      (encList encNat) (encList encNat) :=
    filter (bne id' (const 0))
  have names := select.comp (CNF.computableInPolyTime_distinctVars encNat)
  exact listAppend' (map flipHub_poly) ((map negativeRow_poly).comp names)

private theorem addSigns_size (g : CNF Nat) (width : ∀ c ∈ g, c.length ≤ 3) :
    (addSigns g).length ≤ 4 * g.length := by
  have added : (g.distinctVars.filter (fun v => v != 0)).length ≤ 3 * g.length := by
    exact (List.length_filter_le ..).trans
      (g.length_distinctVars ▸ CNF.numVars_le_mul_length width)
  simp only [addSigns, List.length_append, List.length_map]
  omega

def logSignedReduce (f : CNF Nat) : CNF Nat := addSigns (logReduce f)

theorem logSignedReduce_poly : ComputableInPolyTime logSignedReduce encCNF encCNF :=
  addSigns_poly.comp logReduce_poly

theorem logSignedReduce_correct (f : CNF Nat) : (logSignedReduce f).Satisfiable ↔ f ∈ ThreeSAT :=
  (signedPad_sat _ (SupportBlindReduction.reduceThreeSAT f)).trans
    ((pad_sat _ (SupportBlindReduction.reduceThreeSAT f)).symm.trans (logReduce_correct f))

theorem logSignedReduce_fixed (f : CNF Nat) : LogJointFixed (logSignedReduce f) := by
  let source := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have width : ∀ c ∈ logPad source, c.length ≤ 3 := fun c hc => ((pad_shape _ source shape).1 c hc).1.le
  have size : (logSignedReduce f).length ≤ 2 ^ (source.length + 16) :=
    (addSigns_size (logPad source) width).trans (four_logPad_le_pow source shape)
  have allowed : (logSignedReduce f).length.log2 ≤ source.length + 16 := by
    by_cases empty : (logSignedReduce f).length = 0
    · simp [empty]
    have strict : (logSignedReduce f).length < 2 ^ (source.length + 16 + 1) := by
      rw [Nat.pow_succ]
      have positive : 0 < 2 ^ (source.length + 16) := Nat.pow_pos (by decide)
      omega
    exact Nat.le_of_lt_succ ((Nat.log2_lt empty).mpr strict)
  exact signedPad_fixed _ _ allowed source shape

theorem logSignedReduce_signs (f : CNF Nat) {v : Nat} (occurs : v ∈ (logSignedReduce f).vars)
    (sign : Bool) : ∃ c ∈ logSignedReduce f, (v, sign) ∈ c :=
  signedPad_both_signs _ (SupportBlindReduction.reduceThreeSAT f) occurs sign

def SignedLogJointFixed (f : CNF Nat) : Prop :=
  LogJointFixed f ∧ ∀ v ∈ f.vars, ∀ sign : Bool, ∃ c ∈ f, (v, sign) ∈ c

theorem logSignedReduce_promise (f : CNF Nat) : SignedLogJointFixed (logSignedReduce f) :=
  ⟨logSignedReduce_fixed f, fun _ h => logSignedReduce_signs f h⟩

def SignedLogJointFixedSAT : Set (CNF Nat) := {f | SignedLogJointFixed f ∧ f.Satisfiable}

theorem signed_log_fixed_npHard : NPHard encCNF SignedLogJointFixedSAT := by
  have reduction : PolyTimeReducible encCNF encCNF ThreeSAT SignedLogJointFixedSAT := by
    refine ⟨logSignedReduce, logSignedReduce_poly, fun f => ?_⟩
    exact ⟨fun member => ⟨logSignedReduce_promise f, (logSignedReduce_correct f).mpr member⟩,
      fun member => (logSignedReduce_correct f).mp member.2⟩
  exact ThreeSAT_npHard.trans reduction

abbrev SignedLogFixedInput := {f : CNF Nat // SignedLogJointFixed f}

def encSignedLogFixed : SignedLogFixedInput ↪ List Bool :=
  (Function.Embedding.subtype SignedLogJointFixed).trans encCNF

theorem P_eq_NP_of_signed_log_fixed_solver (solver : SignedLogFixedInput → Bool)
    (runtime : ComputableInPolyTime solver encSignedLogFixed encBool)
    (correct : ∀ x, solver x = true ↔ x.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let toFixed (f : CNF Nat) : SignedLogFixedInput := ⟨logSignedReduce f, logSignedReduce_promise f⟩
  have steps : ComputableInPolyTime toFixed encCNF encSignedLogFixed :=
    logSignedReduce_poly.of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ toFixed)
    (runtime.comp steps) _ enc
  intro f
  exact (correct (toFixed f)).trans (logSignedReduce_correct f)

end ScopePadding

#print axioms ScopePadding.signedPad_retains
#print axioms ScopePadding.signedPad_sat
#print axioms ScopePadding.signedPad_both_signs
#print axioms ScopePadding.signedPad_recovers
#print axioms ScopePadding.signedPad_fixed
#print axioms ScopePadding.signed_log_fixed_npHard
#print axioms ScopePadding.P_eq_NP_of_signed_log_fixed_solver
