import ResidualUnitBankAdaptiveScopeProjectionNative
import ResidualThreePortNative

/-! Project a whole region with at most three hidden names onto at most
three actual boundary names. A forbidden boundary word may require
a ternary clause. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeWindow

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open ThreePortEdges (boundary mem_boundary)
open SameScopeTrim (words words_complete value)

set_option maxHeartbeats 1500000

abbrev Query := CNF Nat × Names

def border (q : Query) : Names := boundary (localRows q.1 q.2) q.2

def blend (inside visible : Names) (outer inner : List Bool) (v : Nat) : Bool :=
  if inside.contains v then value inside inner v else value visible outer v

def allowed (q : Query) (outer : List Bool) : Bool :=
  words.any fun inner => (localRows q.1 q.2).eval (blend q.2 (border q) outer inner)

def deny (visible : Names) (outer : List Bool) : Clause Nat :=
  visible.map fun v => (v,!(value visible outer v))

def summary (q : Query) : CNF Nat :=
  (words.filter fun outer => !allowed q outer).map (deny (border q))

def contract (q : Query) : CNF Nat := outsideRows q.1 q.2 ++ summary q

private theorem deny_false (ns : Names) (outer : List Bool) (a : Nat → Bool) :
    (deny ns outer).eval a = false ↔ ∀ v ∈ ns,a v = value ns outer v := by
  rw [Bool.eq_false_iff]
  constructor
  · intro denied v hv
    by_contra neq
    have other : a v = !(value ns outer v) := by
      have h : ∀ x y : Bool,x ≠ y → x = !y := by decide
      exact h _ _ neq
    exact denied ((Clause.eval_eq_true_iff ..).mpr ⟨_,List.mem_map_of_mem (f := fun v => (v,!(value ns outer v))) hv,other⟩)
  · intro agrees yes
    obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    rw [agrees v hv] at ok
    have no : ∀ b : Bool,b ≠ !b := by decide
    exact no _ ok

theorem allows_exact {q : Query} (hidden : q.2.length ≤ 3) {outer : List Bool} :
    allowed q outer = true ↔ ∃ a : Nat → Bool,(localRows q.1 q.2).eval a = true ∧
      ∀ v ∈ border q,a v = value (border q) outer v := by
  constructor
  · intro found
    obtain ⟨inner,_,ok⟩ := List.any_eq_true.mp found
    refine ⟨blend q.2 (border q) outer inner,ok,?_⟩
    intro v hv
    have off := (mem_boundary.mp hv).2
    simp [blend,off]
  · rintro ⟨a,ha,agree⟩
    obtain ⟨inner,listed,values⟩ := words_complete q.2 hidden a
    refine List.any_eq_true.mpr ⟨inner,listed,?_⟩
    have correct : ∀ v ∈ (localRows q.1 q.2).vars,blend q.2 (border q) outer inner v = a v := by
      intro v hv
      by_cases used : v ∈ q.2
      · simpa [blend,used] using values v used
      · simpa [blend,used] using (agree v (mem_boundary.mpr ⟨hv,used⟩)).symm
    exact (CNF.eval_congr correct).trans ha

theorem summary_exact {q : Query} (hidden : q.2.length ≤ 3) (ports : (border q).length ≤ 3)
    (a : Nat → Bool) : (summary q).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ q.2,b v = a v) ∧ (localRows q.1 q.2).eval b = true := by
  constructor
  · intro model
    obtain ⟨outer,listed,agrees⟩ := words_complete (border q) ports a
    have ready : allowed q outer = true := by
      by_contra no
      have miss : outer ∈ words.filter (fun w => !allowed q w) := List.mem_filter.mpr ⟨listed,by simp [no]⟩
      have bad := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem miss)
      have value := (deny_false _ _ _).mpr (fun v hv => (agrees v hv).symm)
      exact Bool.false_ne_true (value.symm.trans bad)
    obtain ⟨w,works,same⟩ := (allows_exact hidden).mp ready
    let b (v : Nat) := if v ∈ q.2 then w v else a v
    refine ⟨b,fun _ hv => ite_eq_right hv,?_⟩
    have correct : ∀ v ∈ (localRows q.1 q.2).vars,b v = w v := by
      intro v hv
      by_cases inside : v ∈ q.2
      · simp [b,inside]
      · have on := mem_boundary.mpr ⟨hv,inside⟩
        exact (ite_eq_right inside).trans ((agrees v on).symm.trans (same v on).symm)
    exact (CNF.eval_congr correct).trans works
  · rintro ⟨b,off,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    obtain ⟨outer,hOuter,rfl⟩ := List.mem_map.mp hr
    have fail := (List.mem_filter.mp hOuter).2
    by_contra bad
    have false_ := Bool.eq_false_iff.mpr bad
    have same := (deny_false _ _ _).mp false_
    have allowed_ := (allows_exact (q := q) hidden).mpr ⟨b,model,fun v hv =>
      (off v (mem_boundary.mp hv).2).trans (same v hv)⟩
    simp [allowed_] at fail

theorem contract_exact {q : Query} (hidden : q.2.length ≤ 3) (ports : (border q).length ≤ 3)
    (a : Nat → Bool) : (contract q).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ q.2,b v = a v) ∧ q.1.eval b = true :=
  TwoTerminal.combine_exact a (summary_exact hidden ports a)

theorem summary_count (q : Query) : (summary q).length ≤ 8 := by
  rw [summary,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by rfl : words.length = 8)

theorem summary_row {q : Query} {r : Clause Nat} (hit : r ∈ summary q) :
    r.length = (border q).length ∧ ∀ l ∈ r,l.1 ∈ border q := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hit
  refine ⟨List.length_map _,?_⟩
  intro l hl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  exact hv

theorem contract_names (q : Query) {v : Nat} (live : v ∈ (contract q).distinctVars) :
    v ∈ q.1.distinctVars ∧ v ∉ q.2 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp live)
  rcases List.mem_append.mp hr with outside | added
  · obtain ⟨old,off⟩ := mem_outside.mp outside
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,old,b,hl⟩),off _ hl⟩
  · obtain ⟨seen,off⟩ := mem_boundary.mp ((summary_row added).2 _ hl)
    obtain ⟨c,hc,s,hlit⟩ := CNF.mem_vars.mp seen
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,(mem_local.mp hc).1,s,hlit⟩),off⟩

/-- Repeating names gives all one- and two-name candidates as well. -/
def catalogue (f : CNF Nat) : List Names :=
  let ns := f.distinctVars
  ns.flatMap fun x => ns.flatMap fun y => ns.map fun z => [x,y,z].dedup

theorem catalogue_count (f : CNF Nat) : (catalogue f).length = f.numVars ^ 3 := by
  simp [catalogue,List.length_flatMap,List.map_const',List.sum_replicate,CNF.length_distinctVars,pow_succ,Nat.mul_assoc]

theorem candidate_shape {f : CNF Nat} {s : Names} (listed : s ∈ catalogue f) :
    s ≠ [] ∧ s.length ≤ 3 ∧ s.Nodup ∧ s ⊆ f.distinctVars := by
  obtain ⟨x,hx,middle⟩ := List.mem_flatMap.mp listed
  obtain ⟨y,hy,inner⟩ := List.mem_flatMap.mp middle
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inner
  refine ⟨fun h => ?_,(List.dedup_sublist _).length_le,List.nodup_dedup _,?_⟩
  · have live : x ∈ ([x,y,z] : Names).dedup := List.mem_dedup.mpr (by simp)
    simp [h] at live
  · intro v hv
    simp only [List.mem_dedup,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption

theorem candidate_complete {f : CNF Nat} {s : Names} (nonempty : s ≠ [])
    (small : s.length ≤ 3) (unique : s.Nodup) (live : s ⊆ f.distinctVars) : s ∈ catalogue f := by
  cases s with
  | nil => contradiction
  | cons x tl =>
    cases tl with
    | nil =>
      have seen := live (List.mem_singleton_self x)
      exact List.mem_flatMap.mpr ⟨x,seen,List.mem_flatMap.mpr ⟨x,seen,
        List.mem_map.mpr ⟨x,seen,by simp⟩⟩⟩
    | cons y tail =>
      have xLive := live (List.mem_cons_self : x ∈ x::y::tail)
      have yLive := live (by simp : y ∈ x::y::tail)
      cases tail with
      | nil =>
        have ne : x ≠ y := by simpa using unique
        exact List.mem_flatMap.mpr ⟨x,xLive,List.mem_flatMap.mpr ⟨y,yLive,
          List.mem_map.mpr ⟨y,yLive,by simp [ne]⟩⟩⟩
      | cons z rest =>
        have emp : rest = [] := List.length_eq_zero_iff.mp (by simp at small; omega)
        subst rest
        have zLive := live (by simp : z ∈ [x,y,z])
        exact List.mem_flatMap.mpr ⟨x,xLive,List.mem_flatMap.mpr ⟨y,yLive,
          List.mem_map.mpr ⟨z,zLive,List.dedup_eq_self.mpr unique⟩⟩⟩

def fitsWindow (q : Query) : Bool := decide ((border q).length ≤ 3)

def find (f : CNF Nat) : Option Names := (catalogue f).find? fun s => fitsWindow (f,s)

theorem find_found {f : CNF Nat} {s : Names} (hit : find f = some s) :
    s ≠ [] ∧ s.length ≤ 3 ∧ s.Nodup ∧ s ⊆ f.distinctVars ∧ (border (f,s)).length ≤ 3 := by
  obtain ⟨one,small,unique,live⟩ := candidate_shape (List.mem_of_find?_eq_some hit)
  have fit : fitsWindow (f,s) = true := List.find?_some (p := fun s => fitsWindow (f,s)) hit
  exact ⟨one,small,unique,live,of_decide_eq_true fit⟩

def NoWindow (f : CNF Nat) : Prop :=
  ∀ s : Names,s ≠ [] → s.length ≤ 3 → s.Nodup → s ⊆ f.distinctVars → 3 < (border (f,s)).length

theorem find_none_iff (f : CNF Nat) : find f = none ↔ NoWindow f := by
  unfold find
  rw [List.find?_eq_none]
  constructor
  · intro no s pos small unique live
    exact Nat.lt_of_not_ge fun fit => no s (candidate_complete pos small unique live) (decide_eq_true fit)
  · intro no s hs h
    obtain ⟨pos,small,unique,live⟩ := candidate_shape hs
    exact (Nat.not_le_of_lt (no s pos small unique live)) (of_decide_eq_true h)

theorem no_window_scope_core {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (no : NoWindow f) : ScopeProjection.IsCore f := by
  intro r hr v hv
  by_contra privateName
  obtain ⟨⟨u,sign⟩,literal,rfl⟩ := List.mem_map.mp hv
  have live : u ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,sign,literal⟩)
  have sub : border (f,[u]) ⊆ SameScopeTrim.scope r := by
    intro w hw
    obtain ⟨source,used,b,lit⟩ := CNF.mem_vars.mp (mem_boundary.mp hw).1
    obtain ⟨exists_,l,hl,same⟩ := mem_local.mp used
    have incident : u ∈ SameScopeTrim.scope source := (List.mem_singleton.mp same) ▸ List.mem_map_of_mem hl
    have eq : SameScopeTrim.equalScope r source = true := by
      cases key : SameScopeTrim.equalScope r source
      · exact (privateName (ScopeProjection.shared_iff.mpr ⟨source,exists_,key,incident⟩)).elim
      · rfl
    exact ((SameScopeTrim.equalScope_exact.mp eq) w).mpr (List.mem_map_of_mem lit)
  have nodup : (border (f,[u])).Nodup := (CNF.nodup_distinctVars _).filter _
  have few : (border (f,[u])).length ≤ 3 :=
    (nodup.length_le_of_subset sub).trans (by simpa [SameScopeTrim.scope] using width r hr)
  have singleton : [u] ⊆ f.distinctVars := fun v h => (List.mem_singleton.mp h).symm ▸ live
  exact (Nat.not_le_of_lt (no [u] (by simp) (by simp) (by simp) singleton)) few

def step (f : CNF Nat) : CNF Nat :=
  let projected := ScopeProjection.project f
  if projected == f then (find f).elim f (fun s => contract (f,s)) else projected

private theorem step_projects {f : CNF Nat} (changed : ScopeProjection.project f ≠ f) :
    step f = ScopeProjection.project f := by simp [step,changed]

private theorem step_no_window {f : CNF Nat} (same : ScopeProjection.project f = f) (h : find f = none) :
    step f = f := by simp [step,same,h]

private theorem step_contracts {f : CNF Nat} {s : Names} (same : ScopeProjection.project f = f)
    (h : find f = some s) : step f = contract (f,s) := by simp [step,same,h]

theorem step_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases before : ScopeProjection.project f = f
  · cases h : find f with
    | none => rw [step_no_window before h]
    | some s =>
      obtain ⟨_,small,_,_,ports⟩ := find_found h
      rw [step_contracts before h]
      constructor
      · rintro ⟨a,model⟩
        obtain ⟨b,_,hb⟩ := (contract_exact small ports a).mp model
        exact ⟨b,hb⟩
      · rintro ⟨b,model⟩
        exact ⟨b,(contract_exact small ports b).mpr ⟨b,fun _ _ => rfl,model⟩⟩
  · rw [step_projects before]
    exact ScopeProjection.project_sat f width

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ step f,r.length ≤ 3 := by
  by_cases before : ScopeProjection.project f = f
  · cases h : find f with
    | none => rwa [step_no_window before h]
    | some s =>
      rw [step_contracts before h]
      intro r hr
      rcases List.mem_append.mp hr with old | added
      · exact width r (mem_outside.mp old).1
      · exact (summary_row added).1.le.trans (find_found h).2.2.2.2
  · rw [step_projects before]
    exact ScopeProjection.project_width width

theorem step_names (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  by_cases before : ScopeProjection.project f = f
  · cases h : find f with
    | none => rwa [step_no_window before h] at hv
    | some s => exact (contract_names (f,s) (step_contracts before h ▸ hv)).1
  · rw [step_projects before] at hv
    exact CNF.mem_distinctVars.mpr (ScopeProjection.project_names (CNF.mem_distinctVars.mp hv))

theorem step_rows_bound (f : CNF Nat) : (step f).length ≤ f.length + 8 := by
  by_cases before : ScopeProjection.project f = f
  · cases h : find f with
    | none => rw [step_no_window before h]; exact Nat.le_add_right ..
    | some s =>
      rw [step_contracts before h,contract,List.length_append]
      exact Nat.add_le_add (List.length_filter_le ..) (summary_count _)
  · rw [step_projects before]
    exact (ScopeProjection.project_row_count f).trans (Nat.le_add_right ..)

theorem step_changes_decrease {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (changed : step f ≠ f) : (step f).numVars < f.numVars := by
  by_cases before : ScopeProjection.project f = f
  · cases h : find f with
    | none => exact (changed (step_no_window before h)).elim
    | some s =>
      obtain ⟨nonempty,_,_,active,_⟩ := find_found h
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
      have apart : v ∉ (step f).distinctVars := fun live =>
        (contract_names (f,s) (step_contracts before h ▸ live)).2 hv
      have original : v ∈ f.vars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (active hv))
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
      · intro u hu
        exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (step_names f
          (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp hu))))
      · intro eq
        exact apart (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp (eq.symm ▸ original)))
  · rw [step_projects before]
    exact ScopeProjection.project_change_decreases width before

theorem step_fixed_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    step f = f ↔ ScopeProjection.IsCore f ∧ NoWindow f := by
  by_cases before : ScopeProjection.project f = f
  · have core := (ScopeProjection.project_fixed_iff width).mp before
    cases h : find f with
    | none =>
      exact ⟨fun _ => ⟨core,(find_none_iff f).mp h⟩,fun _ => step_no_window before h⟩
    | some s =>
      obtain ⟨nonempty,_,_,active,_⟩ := find_found h
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
      have cannot : step f ≠ f := by
        intro same
        have uncut : v ∈ (step f).distinctVars := same.symm ▸ active hv
        exact (contract_names (f,s) (step_contracts before h ▸ uncut)).2 hv
      exact ⟨fun eq => (cannot eq).elim,fun known => by
        have miss := (find_none_iff f).mpr known.2
        rw [h] at miss
        contradiction⟩
  · exact ⟨fun eq => (before ((step_projects before).symm.trans eq)).elim,
      fun known => (before ((ScopeProjection.project_fixed_iff width).mpr known.1)).elim⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeWindow
