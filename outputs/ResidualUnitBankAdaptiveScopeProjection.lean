import ResidualSameScopeNative
import ResidualUnitBankAdaptiveMixedCore

/-! Eliminate variables confined to a single exact-scope group. Each output
clause is obtained from one input clause, and the cached truth table decides
whether that shortened clause belongs to the projection. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Cache scope equalScope equalScope_exact headOfScope headOfScope_mem headOfScope_shared
  group groups_same table consequence consequence_exact cache fetch fetch_cached_table)

set_option maxHeartbeats 1500000

def shared (f : CNF Nat) (r : Clause Nat) (v : Nat) : Bool :=
  f.any (fun q => !equalScope r q && (scope q).contains v)

theorem shared_iff {f : CNF Nat} {r : Clause Nat} {v : Nat} :
    shared f r v = true ↔ ∃ q ∈ f,equalScope r q = false ∧ v ∈ scope q := by
  simp [shared,List.any_eq_true,Bool.and_eq_true]

private theorem shared_same {f : CNF Nat} {r q : Clause Nat} (same : equalScope r q = true) (v : Nat) :
    shared f r v = shared f q v := by
  have agree : equalScope r = equalScope q := by
    funext t
    rw [Bool.eq_iff_iff,equalScope_exact,equalScope_exact]
    exact ⟨fun h v => ((equalScope_exact.mp same) v).symm.trans (h v),
      fun h v => ((equalScope_exact.mp same) v).trans (h v)⟩
  simp [shared,agree]

def boundaryClause (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => shared f r l.1

def project (f : CNF Nat) : CNF Nat :=
  let indexed := cache f
  (f.filter fun r => consequence (fetch indexed r) (boundaryClause f r)).map (boundaryClause f)

private theorem boundary_mem {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ boundaryClause f r ↔ l ∈ r ∧ shared f r l.1 = true := List.mem_filter

theorem entails_boundary {f : CNF Nat} {r : Clause Nat}
    (width : ∀ q ∈ f,q.length ≤ 3) (used : r ∈ f) :
    consequence (fetch (cache f) r) (boundaryClause f r) = true ↔
      ∀ a : Nat → Bool,(group f r).eval a = true → (boundaryClause f r).eval a = true := by
  obtain ⟨s,hs,eq,value⟩ := fetch_cached_table used
  rw [value,consequence_exact f (width s hs),← groups_same eq]
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact ((equalScope_exact.mp eq) _).mp (List.mem_map_of_mem (boundary_mem.mp hl).1)

theorem project_row {f : CNF Nat} {u : Clause Nat} (used : u ∈ project f) :
    ∃ r ∈ f,u = boundaryClause f r := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  exact ⟨r,(List.mem_filter.mp hr).1,rfl⟩

theorem project_row_count (f : CNF Nat) : (project f).length ≤ f.length := by
  unfold project
  exact (List.length_map ..).le.trans (List.length_filter_le ..)

private theorem forces_projection {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {a : Nat → Bool}
    (model : f.eval a = true) : (project f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨q,kept,rfl⟩ := List.mem_map.mp hr
  obtain ⟨used,yes⟩ := List.mem_filter.mp kept
  have localModel : (group f q).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun u hu => (CNF.eval_eq_true_iff ..).mp model u (List.mem_filter.mp hu).1
  exact (entails_boundary width used).mp yes a localModel

private theorem same_on_false_boundary {f : CNF Nat} {r t : Clause Nat} {a b : Nat → Bool}
    (same : equalScope r t = true) (left : (boundaryClause f t).eval a ≠ true)
    (right : (boundaryClause f t).eval b ≠ true) :
    ∀ v ∈ scope r,shared f r v = true → b v = a v := by
  intro v hv common
  obtain ⟨⟨w,sign⟩,original,rfl⟩ := List.mem_map.mp (((equalScope_exact.mp same) v).mp hv)
  have kept : (w,sign) ∈ boundaryClause f t :=
    boundary_mem.mpr ⟨original,(shared_same same w) ▸ common⟩
  have leftNo : a w ≠ sign := fun yes => left ((Clause.eval_eq_true_iff ..).mpr ⟨_,kept,yes⟩)
  have rightNo : b w ≠ sign := fun yes => right ((Clause.eval_eq_true_iff ..).mpr ⟨_,kept,yes⟩)
  have bits : ∀ x y z : Bool,x ≠ z → y ≠ z → x = y := by decide
  exact bits _ _ _ rightNo leftNo

private theorem lift_group {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {a : Nat → Bool}
    (model : (project f).eval a = true) {r : Clause Nat} :
    ∃ b : Nat → Bool,r ∈ f → (group f r).eval b = true ∧
      ∀ v ∈ scope r,shared f r v = true → b v = a v := by
  classical
  by_cases used : r ∈ f
  · suffices has : ∃ b : Nat → Bool,(group f r).eval b = true ∧
        ∀ v ∈ scope r,shared f r v = true → b v = a v by
      obtain ⟨b,works⟩ := has
      exact ⟨b,fun _ => works⟩
    by_contra missing
    have bad : (group f r).eval a ≠ true := fun h => missing ⟨a,h,fun _ _ _ => rfl⟩
    have broken : ∃ t ∈ group f r,t.eval a ≠ true := by
      by_contra missingRow
      apply bad
      exact (CNF.eval_eq_true_iff ..).mpr (fun q hq => by by_contra no; exact missingRow ⟨q,hq,no⟩)
    obtain ⟨t,ht,falseRow⟩ := broken
    obtain ⟨inF,same⟩ := List.mem_filter.mp ht
    have falsePad : (boundaryClause f t).eval a ≠ true := by
      intro yes
      obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact falseRow ((Clause.eval_eq_true_iff ..).mpr ⟨l,(boundary_mem.mp hl).1,ok⟩)
    have proof : consequence (fetch (cache f) t) (boundaryClause f t) = true := by
      apply (entails_boundary width inF).mpr
      intro b good
      by_contra no
      exact missing ⟨b,(groups_same same).symm ▸ good,same_on_false_boundary same falsePad no⟩
    have present : boundaryClause f t ∈ project f :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨inF,proof⟩)
    exact falsePad ((CNF.eval_eq_true_iff ..).mp model _ present)
  · exact ⟨a,fun h => (used h).elim⟩

private theorem unique_private_scope {f : CNF Nat} {r q : Clause Nat} {v : Nat}
    (hidden : ¬ shared f r v = true) (other : q ∈ f) (within : v ∈ scope q) :
    equalScope r q = true := by
  cases h : equalScope r q
  · exact (hidden (shared_iff.mpr ⟨q,other,h,within⟩)).elim
  · rfl

theorem project_eval_exact (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (project f).eval a = true ↔ ∃ b : Nat → Bool, f.eval b = true ∧
      ∀ r ∈ f,∀ v ∈ scope r,shared f r v = true → b v = a v := by
  constructor
  · intro model
    classical
    choose readback readback_agrees using (fun r : Clause Nat => lift_group width (r := r) model)
    let owns (v : Nat) := ∃ r ∈ f,v ∈ scope r ∧ ¬ shared f r v = true
    let b (v : Nat) : Bool :=
      if h : owns v then readback (headOfScope f h.choose) v else a v
    have boundary (r : Clause Nat) (hr : r ∈ f) (v : Nat) (hv : v ∈ scope r)
        (external : shared f r v = true) : b v = a v := by
      have none : ¬ owns v := by
        rintro ⟨q,_,_,privateQ⟩
        have eq := unique_private_scope privateQ hr hv
        exact privateQ ((shared_same (f := f) eq v).symm ▸ external)
      change (if h : owns v then readback (headOfScope f h.choose) v else a v) = _
      rw [dite_eq_right none]
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,boundary⟩
    intro r hr
    let key := headOfScope f r
    obtain ⟨keyUsed,same⟩ := headOfScope_mem hr
    obtain ⟨modelOf,agree⟩ := readback_agrees key keyUsed
    have rInGroup : r ∈ group f key := List.mem_filter.mpr
      ⟨hr,equalScope_exact.mpr (fun v => ((equalScope_exact.mp same) v).symm)⟩
    have equalAt (v : Nat) (hv : v ∈ scope r) : b v = readback key v := by
      by_cases external : shared f r v = true
      · exact (boundary r hr v hv external).trans
          (agree _ ((equalScope_exact.mp same) v |>.mp hv) ((shared_same same v) ▸ external)).symm
      · have found : owns v := ⟨r,hr,hv,external⟩
        have q := found.choose_spec
        have eq := unique_private_scope external q.1 q.2.1
        change (if h : owns v then readback (headOfScope f h.choose) v else a v) = readback key v
        rw [dite_eq_left found,← headOfScope_shared hr eq]
    have yes := (CNF.eval_eq_true_iff ..).mp modelOf r rInGroup
    obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(equalAt l.1 (List.mem_map_of_mem hl)).trans ok⟩
  · rintro ⟨b,model,agree⟩
    have same : ∀ v ∈ (project f).vars,b v = a v := by
      intro v hv
      obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
      obtain ⟨q,hq,rfl⟩ := project_row hr
      have ht := boundary_mem.mp hl
      exact agree q hq _ (List.mem_map_of_mem ht.1) ht.2
    exact (CNF.eval_congr same).symm.trans (forces_projection width model)

theorem project_sat (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) :
    (project f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,back,_⟩ := (project_eval_exact f width a).mp model
    exact ⟨b,back⟩
  · rintro ⟨a,model⟩
    exact ⟨a,forces_projection width model⟩

theorem project_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ project f,r.length ≤ 3 := by
  intro r hr
  obtain ⟨q,used,rfl⟩ := project_row hr
  exact (List.length_filter_le ..).trans (width q used)

theorem project_names {f : CNF Nat} : (project f).vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,found⟩ := CNF.mem_vars.mp hv
  obtain ⟨q,hq,rfl⟩ := project_row hr
  exact CNF.mem_vars.mpr ⟨q,hq,b,(boundary_mem.mp found).1⟩

theorem private_name_disappears {f : CNF Nat} {r : Clause Nat} {v : Nat}
    (privateHere : ¬ shared f r v = true) : v ∉ (project f).vars := by
  intro live
  obtain ⟨q,hq,b,atQ⟩ := CNF.mem_vars.mp live
  obtain ⟨s,hs,rfl⟩ := project_row hq
  obtain ⟨used,both⟩ := boundary_mem.mp atQ
  have eq := unique_private_scope privateHere hs (List.mem_map_of_mem used)
  exact privateHere ((shared_same eq v).symm ▸ both)

def IsCore (f : CNF Nat) : Prop := ∀ r ∈ f,∀ v ∈ scope r,shared f r v = true

theorem project_fixed_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : project f = f ↔ IsCore f := by
  constructor
  · intro eq r hr v hv
    by_contra hidden
    obtain ⟨⟨w,bit⟩,used,rfl⟩ := List.mem_map.mp hv
    have live : w ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,bit,used⟩
    exact private_name_disappears hidden (eq.symm ▸ live)
  · intro core
    have each (r : Clause Nat) (hr : r ∈ f) : boundaryClause f r = r :=
      List.filter_eq_self.mpr (fun _ hl => core r hr _ (List.mem_map_of_mem hl))
    have filters (r : Clause Nat) (hr : r ∈ f) :
        consequence (fetch (cache f) r) (boundaryClause f r) = true :=
      (entails_boundary width hr).mpr (fun a h => by
        rw [each r hr]
        exact (CNF.eval_eq_true_iff ..).mp h r (SameScopeTrim.group_self hr))
    unfold project
    dsimp only
    rw [List.filter_eq_self.mpr filters]
    have same : List.map (boundaryClause f) f = List.map id f := List.map_congr_left each
    simpa only [List.map_id_fun,id_eq] using same

theorem project_change_decreases {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (changed : project f ≠ f) : (project f).numVars < f.numVars := by
  have somePrivate : ∃ r ∈ f,∃ v ∈ scope r,¬ shared f r v = true := by
    by_contra no
    apply changed ((project_fixed_iff width).mpr ?_)
    intro r hr v hv
    by_contra h
    exact no ⟨r,hr,v,hv,h⟩
  obtain ⟨r,hr,v,hv,privateHere⟩ := somePrivate
  obtain ⟨⟨w,bit⟩,used,rfl⟩ := List.mem_map.mp hv
  have live : w ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,bit,used⟩
  have gone := private_name_disappears privateHere
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · exact fun v hv => List.mem_toFinset.mpr (project_names (List.mem_toFinset.mp hv))
  · intro eq
    exact gone (List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr live))

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection
