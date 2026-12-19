import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBoardBasis
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.EqualQuotient

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open SignedSharing (Form Source Triple rowHolds)
open IncidentEquality.Batch (lookup)

set_option maxHeartbeats 950000

abbrev Oracle := GuardImplicationTable.Oracle
abbrev Names := List Nat
abbrev Plan := List (Nat × Nat)

def Agrees (f : CNF Nat) (x y : Nat) : Prop :=
  ∀ a, f.eval a = true → a x = a y

def same (o : Oracle) (x y : Nat) : Bool :=
  GuardImplicationTable.precedes o (x,true) (y,true) &&
  GuardImplicationTable.precedes o (y,true) (x,true)

theorem same_exact {s : State} (width : Width s) (x y : Nat) :
    same (GuardImplicationTable.build s.1) x y = true ↔ Agrees s.1 x y := by
  simp only [same,Bool.and_eq_true_iff,GuardImplicationTable.precedes_exact width]
  simp only [GuardAnchorOrder.Precedes,Literal.eval,beq_iff_eq,Agrees]
  constructor
  · rintro ⟨forward,backward⟩ a model
    specialize forward a model
    specialize backward a model
    cases hx : a x <;> cases hy : a y <;> simp_all
  · intro equal
    constructor
    · intro a model on
      exact (equal a model).symm.trans on
    · intro a model on
      exact (equal a model).trans on

def eligible (o : Oracle) (ks : Names) (x : Nat) : Names := ks.filter (same o x)

def least (o : Oracle) (ks : Names) (x : Nat) : Nat := (eligible o ks x).foldl min x

private theorem fold_min_facts (xs : Names) (seed : Nat) :
    let v := xs.foldl min seed
    (v = seed ∨ v ∈ xs) ∧ v ≤ seed ∧ ∀ x ∈ xs,v ≤ x := by
  have eq : (seed::xs).min? = some (xs.foldl min seed) := List.min?_cons'
  obtain ⟨listed,below⟩ := List.min?_eq_some_iff.mp eq
  exact ⟨List.mem_cons.mp listed,below seed List.mem_cons_self,
    fun y used => below y (List.mem_cons_of_mem _ used)⟩

def buildPlan (s : State) : Plan :=
  let ks := Projected.keys s
  let o := GuardImplicationTable.build s.1
  ks.map fun x => (x,least o ks x)

def representative (s : State) : Nat → Nat := lookup (buildPlan s)

theorem representative_lookup {s : State} {x : Nat} (named : x ∈ Projected.keys s) :
    representative s x = least (GuardImplicationTable.build s.1) (Projected.keys s) x := by
  unfold representative lookup
  cases found : (buildPlan s).find? (fun p => p.1 == x) with
  | some p =>
    obtain ⟨y,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    have key : y = x := (congrArg Prod.fst eq).trans
      (beq_iff_eq.mp (List.find?_some (p := fun (item : Nat × Nat) => item.1 == x) found))
    have second := (congrArg Prod.snd eq).symm
    rw [Option.map_some,Option.getD_some,second,key]
  | none =>
    have listed : (x,least (GuardImplicationTable.build s.1) (Projected.keys s) x) ∈ buildPlan s :=
      List.mem_map_of_mem named
    exact ((List.find?_eq_none.mp found) _ listed (by simp)).elim

theorem representative_spec {s : State} (width : Width s) {x : Nat}
    (named : x ∈ Projected.keys s) :
    representative s x ∈ Projected.keys s ∧ Agrees s.1 x (representative s x) ∧
      ∀ y ∈ Projected.keys s,Agrees s.1 x y → representative s x ≤ y := by
  rw [representative_lookup named]
  obtain ⟨chosen,_,small⟩ := fold_min_facts (eligible (GuardImplicationTable.build s.1) (Projected.keys s) x) x
  refine ⟨?_,?_⟩
  · rcases chosen with eq | listed
    · rw [show least (GuardImplicationTable.build s.1) (Projected.keys s) x = x from eq]
      exact named
    · exact (List.mem_filter.mp listed).1
  · refine ⟨?_,?_⟩
    · rcases chosen with eq | listed
      · intro a _
        rw [show least (GuardImplicationTable.build s.1) (Projected.keys s) x = x from eq]
      · exact (same_exact width ..).mp (List.mem_filter.mp listed).2
    · intro y used eq
      exact small y (List.mem_filter.mpr ⟨used,(same_exact width ..).mpr eq⟩)

theorem representative_exact {s : State} (width : Width s) {x y : Nat}
    (namedX : x ∈ Projected.keys s) (namedY : y ∈ Projected.keys s) :
    representative s x = representative s y ↔ Agrees s.1 x y := by
  obtain ⟨keyX,modelX,minX⟩ := representative_spec width namedX
  obtain ⟨keyY,modelY,minY⟩ := representative_spec width namedY
  constructor
  · intro eq a valid
    exact (modelX a valid).trans ((congrArg a eq).trans (modelY a valid).symm)
  · intro eq
    exact Nat.le_antisymm
      (minX _ keyY (fun a h => (eq a h).trans (modelY a h)))
      (minY _ keyX (fun a h => (eq a h).symm.trans (modelX a h)))

theorem representative_invariant {s t : State} (widthS : Width s) (widthT : Width t)
    (models : ∀ a, s.1.eval a = true ↔ t.1.eval a = true)
    (names : ∀ x, x ∈ Projected.keys s ↔ x ∈ Projected.keys t)
    {x : Nat} (named : x ∈ Projected.keys s) :
    representative s x = representative t x := by
  obtain ⟨keyS,sameS,minS⟩ := representative_spec widthS named
  obtain ⟨keyT,sameT,minT⟩ := representative_spec widthT ((names x).mp named)
  exact Nat.le_antisymm
    (minS _ ((names _).mpr keyT) (fun a h => sameT a ((models a).mp h)))
    (minT _ ((names _).mp keyS) (fun a h => sameS a ((models a).mpr h)))

def relabel (s : State) (p : Plan) : State :=
  (s.1.relabel (lookup p),Ports.Closure.cleaned (s.2.map (Pivot.rename (lookup p))))

def reduce (s : State) : State := relabel s (buildPlan s)

theorem relabel_model (s : State) (p : Plan) (a : Nat → Bool) :
    Model (relabel s p) a ↔ Model s (a ∘ lookup p) := by
  unfold Model relabel
  rw [CNF.eval_relabel,Ports.Closure.cleaned_source]
  simp only [Source,List.forall_mem_map]
  rfl

theorem reduce_sat {s : State} (width : Width s) : Sat (reduce s) ↔ Sat s := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a ∘ representative s,(relabel_model ..).mp model⟩
  · rintro ⟨a,model,raw⟩
    have agrees {x : Nat} (used : x ∈ Projected.keys s) : a x = a (representative s x) :=
      (representative_spec width used).2.1 a model
    refine ⟨a,(relabel_model ..).mpr ⟨?_,?_⟩⟩
    · exact (CNF.eval_congr fun x used => (agrees (List.mem_dedup.mpr
        (List.mem_append_left _ (CNF.mem_distinctVars.mpr used)))).symm).trans model
    · intro r used
      change rowHolds r (a ∘ representative s)
      have eq (x : Nat) (named : x ∈ Pivot.rowNames r) : a (representative s x) = a x :=
        (agrees (List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,used,named⟩)))).symm
      simpa only [rowHolds,Function.comp_apply,eq r.1 (by simp [Pivot.rowNames]),
        eq r.2.1 (by simp [Pivot.rowNames]),eq r.2.2 (by simp [Pivot.rowNames])] using raw r used

theorem reduce_width {s : State} (width : Width s) : Width (reduce s) := by
  intro r used
  obtain ⟨old,listed,rfl⟩ := List.mem_map.mp used
  simpa only [Clause.relabel,List.length_map] using width old listed

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.EqualQuotient
