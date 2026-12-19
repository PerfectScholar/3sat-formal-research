import ResidualSeedAutarkyCompactFrozenRails
import ResidualSeedAutarkyCompactBitPivotQuery
import ResidualSeedAutarkyCompactComponents

namespace CanonicalResidual.SeedAutarky.Compact.FactoredViews

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (partition partition_eval partition_body partition_binary)
open Paired.RegionalProjection (Bank buildBank live)
open FrozenRails (frozen payloadWith payload_eval payload_width)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
  (parts parts_cover scope scope_source)

set_option maxRecDepth 23500
set_option maxHeartbeats 6800000

abbrev Panel := List Nat × List Bank
abbrev Index := List Nat × List Panel

def panel (f : CNF Nat) : Panel :=
  (f.distinctVars,(BitPivot.queryViews (partition f)).map buildBank)

def panels (f : CNF Nat) : List Panel := (parts f).map panel

def owner (ps : List Panel) (v : Nat) : Option Panel :=
  ps.find? fun p => p.1.contains v

def query (ps : List Panel) (v : Nat) : Bool :=
  match owner ps v with
  | none => true
  | some p => p.2.any (fun table => live table v)

def build (g : CNF Nat) : Index :=
  let names := frozen g
  (names,panels (payloadWith g names))

def active (index : Index) (v : Nat) : Bool :=
  if index.1.contains v then false else query index.2 v

def LocalModel (g : CNF Nat) (a : Nat → Bool) : Prop :=
  g.eval a = true ∧ BitPivot.Permitted (partition g) a

def Visible (f : CNF Nat) (v : Nat) : Prop :=
  v ∉ f.vars ∨ ∃ g ∈ parts f,v ∈ g.vars ∧ ∃ a : Nat → Bool,LocalModel g a ∧ a v = true

def Full (g : CNF Nat) : Prop :=
  ∀ h ∈ parts (FrozenRails.payload g),∀ a : Nat → Bool,BitPivot.Permitted (partition h) a

attribute [local irreducible] BitPivot.queryViews partition frozen payloadWith

private theorem part_subset {f g : CNF Nat} (hg : g ∈ parts f) : g ⊆ f :=
  fun _ used => (parts_cover f).mem_iff.mp (List.mem_flatten.mpr ⟨g,hg,used⟩)

private theorem var_subset {f g : CNF Nat} (hg : g ∈ parts f) : g.vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,inside,bit,lit⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨r,part_subset hg inside,bit,lit⟩

private theorem owner_exists {f : CNF Nat} {v : Nat} (inside : v ∈ f.vars) :
    ∃ g ∈ parts f,v ∈ g.vars := List.mem_flatMap.mp (scope_source f inside)

theorem panel_exact {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 3)
    (zero : g.eval (fun _ => false) = true) (v : Nat) :
    (panel g).2.any (fun table => live table v) = true ↔ ∃ a : Nat → Bool,LocalModel g a ∧ a v = true := by
  have bodyZero := ((partition_eval width (fun _ => false)).mp zero).2
  apply (BitPivot.queryViews_live_exact (partition g) bodyZero (fun r hr => (partition_body g r hr).1)
    (partition_binary g) v).trans
  apply exists_congr
  intro a
  have same : ((partition g).1 ++ (partition g).2).eval a = true ↔ g.eval a = true := by
    rw [CNF.eval_append,Bool.and_eq_true]
    exact (partition_eval width a).symm
  rw [same,LocalModel]
  exact and_assoc.symm

/-- A query only uses the panel of its owning full-support component. -/
theorem query_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (zero : f.eval (fun _ => false) = true) (v : Nat) :
    query (panels f) v = true ↔ Visible f v := by
  unfold query
  cases chosen : owner (panels f) v with
  | none =>
    have absent : v ∉ f.vars := by
      intro inside
      obtain ⟨g,hg,inG⟩ := owner_exists inside
      have indexed : panel g ∈ panels f := List.mem_map_of_mem hg
      have contains : (panel g).1.contains v = true :=
        List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr inG)
      exact (List.find?_eq_none.mp chosen _ indexed) contains
    exact ⟨fun _ => Or.inl absent,fun _ => rfl⟩
  | some p =>
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some chosen)
    have inG : v ∈ g.vars := CNF.mem_distinctVars.mp (List.contains_iff_mem.mp
      (List.find?_some (p := fun p : Panel => p.1.contains v) chosen))
    have localQuery := panel_exact (fun r hr => width r (part_subset hg hr))
      (Components.project_model hg zero) v
    refine localQuery.trans ⟨fun found => Or.inr ⟨g,hg,inG,found⟩,?_⟩
    intro found
    rcases found with absent | ⟨h,hh,inH,hit⟩
    · exact (absent (var_subset hg inG)).elim
    · have eq := Components.part_eq_of_shared hg hh inG inH
      rwa [← eq] at hit

theorem visible_witness {f : CNF Nat} {v : Nat} (zero : f.eval (fun _ => false) = true)
    (seen : Visible f v) :
    ∃ a : Nat → Bool,f.eval a = true ∧ a v = true ∧ ∀ w,a w = true → Visible f w := by
  rcases seen with absent | ⟨g,hg,inG,c,model,on⟩
  · let a (w : Nat) := w == v
    have same : f.eval a = f.eval (fun _ => false) := CNF.eval_congr fun w hw =>
      Bool.eq_false_iff.mpr fun active => absent (beq_iff_eq.mp active ▸ hw)
    exact ⟨a,same.trans zero,beq_iff_eq.mpr rfl,fun w yes => (beq_iff_eq.mp yes).symm ▸ Or.inl absent⟩
  · refine ⟨Components.extend g c,Components.extend_model zero hg model.1,
      (ite_eq_left inG).trans on,?_⟩
    intro w marked
    by_cases here : w ∈ g.vars
    · exact Or.inr ⟨g,hg,here,c,model,(ite_eq_left here).symm.trans marked⟩
    · exact (Bool.false_ne_true ((ite_eq_right here).symm.trans marked)).elim

private theorem payload_zero {g : CNF Nat} (zero : g.eval (fun _ => false) = true) :
    (payloadWith g (frozen g)).eval (fun _ => false) = true := by
  have same : FrozenRails.restore (frozen g) (fun _ => false) = fun _ => false := by
    funext v
    simp [FrozenRails.restore]
  rwa [payload_eval,same]

theorem active_witness {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 3)
    (zero : g.eval (fun _ => false) = true) {v : Nat} (yes : active (build g) v = true) :
    ∃ a : Nat → Bool,g.eval a = true ∧ a v = true ∧ ∀ w,a w = true → active (build g) w = true := by
  let names := frozen g
  let f := payloadWith g names
  have hf := payload_zero zero
  have lookup (w : Nat) := query_exact (f := f) (payload_width width) hf w
  change (if names.contains v then false else query (panels f) v) = true at yes
  have free : ¬ names.contains v = true := fun h => Bool.false_ne_true ((ite_eq_left h).symm.trans yes)
  obtain ⟨a,model,on,support⟩ := visible_witness hf ((lookup v).mp ((ite_eq_right free).symm.trans yes))
  refine ⟨FrozenRails.restore names a,(payload_eval g names a).symm.trans model,(ite_eq_right free).trans on,?_⟩
  intro w activeW
  have freeW : ¬ names.contains w = true := fun h => Bool.false_ne_true ((ite_eq_left h).symm.trans activeW)
  have liveW := support w ((ite_eq_right freeW).symm.trans activeW)
  change (if names.contains w then false else query (panels f) w) = true
  exact (ite_eq_right freeW).trans ((lookup w).mpr liveW)

theorem active_of_full {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 3)
    (zero : g.eval (fun _ => false) = true) (full : Full g) {a : Nat → Bool}
    (model : g.eval a = true) {v : Nat} (on : a v = true) : active (build g) v = true := by
  let names := frozen g
  let f := payloadWith g names
  have fixed := FrozenRails.frozen_fix model
  have agrees : FrozenRails.restore names a v = a v := congrFun fixed v
  have free : ¬ names.contains v = true :=
    fun h => Bool.false_ne_true ((ite_eq_left h).symm.trans (agrees.trans on))
  have residual : f.eval a = true := by
    change (payloadWith g names).eval a = true
    rwa [payload_eval,fixed]
  have hit : Visible f v := by
    by_cases present : v ∈ f.vars
    · obtain ⟨h,hh,inH⟩ := owner_exists present
      exact Or.inr ⟨h,hh,inH,a,⟨Components.project_model hh residual,full h hh a⟩,on⟩
    · exact Or.inl present
  change (if names.contains v then false else query (panels f) v) = true
  exact (ite_eq_right free).trans ((query_exact (payload_width width) (payload_zero zero) v).mpr hit)

/-- Joint observations factor over full-support components, including binary connections. -/
theorem joint_projection (f : CNF Nat) (observed : List Nat) (value : Nat → Bool) :
    (∃ a : Nat → Bool,f.eval a = true ∧ ∀ v ∈ observed,a v = value v) ↔
      ∀ g ∈ parts f,∃ a : Nat → Bool,g.eval a = true ∧
        ∀ v ∈ observed,v ∈ g.vars → a v = value v := by
  constructor
  · rintro ⟨a,model,agrees⟩ g hg
    exact ⟨a,Components.project_model hg model,fun v hv _ => agrees v hv⟩
  · intro localModels
    classical
    let join (v : Nat) : Bool := if h : v ∈ f.vars then
      ((localModels (owner_exists h).choose (owner_exists h).choose_spec.1).choose) v
      else value v
    have matchPart (g : CNF Nat) (hg : g ∈ parts f) (v : Nat) (hv : v ∈ g.vars) :
        join v = (localModels g hg).choose v := by
      have here := var_subset hg hv
      unfold join
      rw [dite_eq_left here]
      have same := Components.part_eq_of_shared (owner_exists here).choose_spec.1 hg
        (owner_exists here).choose_spec.2 hv
      cases same
      rfl
    refine ⟨join,?_,?_⟩
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨g,hg,inG⟩ := List.mem_flatten.mp ((parts_cover f).mem_iff.mpr hr)
      have same := Clause.eval_congr (σ := join) (τ := (localModels g hg).choose)
        (fun l hl => matchPart g hg l.1 (CNF.mem_vars.mpr ⟨r,inG,l.2,hl⟩))
      exact same.trans ((CNF.eval_eq_true_iff ..).mp (localModels g hg).choose_spec.1 r inG)
    · intro v observedV
      by_cases present : v ∈ f.vars
      · obtain ⟨g,hg,here⟩ := owner_exists present
        exact (matchPart g hg v here).trans ((localModels g hg).choose_spec.2 v observedV here)
      · exact dite_eq_right present

/-- Uniformly pinned coordinates are checked once, then each remaining joint observation is local. -/
theorem frozen_joint_projection (g : CNF Nat) (observed : List Nat) (value : Nat → Bool) :
    (∃ a : Nat → Bool,g.eval a = true ∧ ∀ v ∈ observed,a v = value v) ↔
      (∀ v ∈ observed,v ∈ frozen g → value v = false) ∧
      ∀ h ∈ parts (FrozenRails.payload g),∃ a : Nat → Bool,h.eval a = true ∧
        ∀ v ∈ observed,v ∈ h.vars → a v = value v := by
  constructor
  · rintro ⟨a,model,agrees⟩
    have fixed := FrozenRails.frozen_fix model
    have residual : (FrozenRails.payload g).eval a = true := by
      change (payloadWith g (frozen g)).eval a = true
      rwa [payload_eval,fixed]
    refine ⟨?_,(joint_projection (FrozenRails.payload g) observed value).mp ⟨a,residual,agrees⟩⟩
    intro v seen isFrozen
    have curr := congrFun fixed v
    have off : FrozenRails.restore (frozen g) a v = false :=
      ite_eq_left (List.contains_iff_mem.mpr isFrozen)
    exact (agrees v seen).symm.trans (curr.symm.trans off)
  · rintro ⟨pinsAgree,locals⟩
    obtain ⟨a,withModel,agrees⟩ := (joint_projection (FrozenRails.payload g) observed value).mpr locals
    refine ⟨FrozenRails.restore (frozen g) a,(payload_eval g (frozen g) a).symm.trans withModel,?_⟩
    intro v seen
    by_cases fixed : (frozen g).contains v = true
    · exact (ite_eq_left fixed).trans (pinsAgree v seen (List.contains_iff_mem.mp fixed)).symm
    · exact (ite_eq_right fixed).trans (agrees v seen)

#print axioms joint_projection
#print axioms frozen_joint_projection
#print axioms panel_exact
#print axioms query_exact
#print axioms visible_witness
#print axioms active_witness
#print axioms active_of_full

end CanonicalResidual.SeedAutarky.Compact.FactoredViews
