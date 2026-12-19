import ResidualSignedChoiceCyclicSupport
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityRelayClosure
import ResidualScopeGuardImplicationTable

/-! Compute all supported edges with shared reachability rows. -/
namespace CanonicalResidual.SignedChoice.CyclicSupport

open Cslib.Logic.PL Cslib.Complexity Relation Equiv
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
  (directedFormula reachable_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows recordRows read read_records)

abbrev Edges := List (Nat × Nat)
abbrev Graph := List Nat × Edges
abbrev Node (names : List Nat) := {v : Nat // v ∈ names.toFinset}

def Closed (g : Graph) : Prop :=
  (∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1) ∧ ∀ v ∈ g.1,(v,v) ∈ g.2

def arc (g : Graph) (v w : Node g.1) : Prop := (v.val,w.val) ∈ g.2

def reachRows (g : Graph) : Rows :=
  recordRows (g.1.map fun v => (v,true)) (TwoSAT.reach (directedFormula g.2))

def supported (g : Graph) : Edges :=
  let table := reachRows g
  g.2.filter (fun (v,w) => (read table (w,true)).contains (v,true))

private theorem lift_path {g : Graph} (closed : Closed g) {v w : Nat}
    (start : v ∈ g.1.toFinset) (path : Reach (fun u z => (u,z) ∈ g.2) v w) (finish : w ∈ g.1.toFinset) :
    Reach (arc g) ⟨v,start⟩ ⟨w,finish⟩ := by
  induction path with
  | refl => exact .refl
  | @tail u w _ step ih =>
    have inside := List.mem_toFinset.mpr (closed.1 _ step).1
    exact (ih inside).tail step

private theorem project_path {g : Graph} {v w : Node g.1} (path : Reach (arc g) v w) :
    Reach (fun u z => (u,z) ∈ g.2) v.val w.val := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step

theorem supported_exact {g : Graph} (closed : Closed g) {v w : Node g.1} :
    (v.val,w.val) ∈ supported g ↔ Allowed (arc g) v w := by
  have live : (w.val,true) ∈ g.1.map (fun z => (z,true)) := List.mem_map_of_mem (List.mem_toFinset.mp w.property)
  have sees : (v.val,true) ∈ read (reachRows g) (w.val,true) ↔
      Reach (fun u z => (u,z) ∈ g.2) w.val v.val := by
    rw [reachRows,read_records,ite_eq_left live]
    exact reachable_exact (closed.2 _ (List.mem_toFinset.mp w.property))
  simp only [supported,List.mem_filter,List.contains_iff_mem,sees]
  constructor
  · rintro ⟨there,back⟩
    exact ⟨there,lift_path closed w.property back v.property⟩
  · exact fun ⟨there,back⟩ => ⟨there,project_path back⟩

def alternatives (es : Edges) (v : Nat) : List Nat :=
  (((es.filter (fun e => e.1 == v && e.2 != v)).map Prod.snd).dedup)

theorem alternatives_mem {es : Edges} {v w : Nat} :
    w ∈ alternatives es v ↔ (v,w) ∈ es ∧ w ≠ v := by
  simp only [alternatives,List.mem_dedup,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨⟨a,b⟩,⟨h,rfl,apart⟩,rfl⟩
    exact ⟨h,apart⟩
  · rintro ⟨h,apart⟩
    exact ⟨(v,w),⟨h,rfl,apart⟩,rfl⟩

def groups (g : Graph) : List (Nat × List Nat) :=
  let es := supported g
  g.1.map fun v => (v,alternatives es v)

def overflow (xs : List (Nat × List Nat)) : Bool := xs.any (fun x => decide (1 < x.2.length))

def proposed (xs : List (Nat × List Nat)) : Edges := xs.map (fun x => (x.1,x.2.headD x.1))

def compress (g : Graph) : Option Edges :=
  let xs := groups g
  if overflow xs then none else some (proposed xs)

private theorem len_le_one_of_unique {xs : List Nat} (nodup : xs.Nodup)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs,a = b) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b rest =>
      have eq := unique a (by simp) b (by simp)
      exact ((List.nodup_cons.mp nodup).1 (by rw [eq]; simp)).elim

private theorem equal_in_short {xs : List Nat} (short : xs.length ≤ 1) {a b : Nat}
    (left : a ∈ xs) (right : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at left
  | cons head tail =>
    cases tail with
    | nil => exact (List.mem_singleton.mp left).trans (List.mem_singleton.mp right).symm
    | cons next rest => simp at short

theorem width_check {g : Graph} (closed : Closed g) :
    overflow (groups g) = false ↔ AtMostOneOther (arc g) := by
  have check : overflow (groups g) = false ↔ ∀ v ∈ g.1,(alternatives (supported g) v).length ≤ 1 := by
    simp [overflow,groups,List.any_eq_false]
  rw [check]
  constructor
  · intro limit v x y vx vy ex ey
    apply Subtype.ext
    apply equal_in_short (limit v.val (List.mem_toFinset.mp v.property))
    · exact alternatives_mem.mpr ⟨supported_exact closed |>.mpr ex,fun h => vx (Subtype.ext h)⟩
    · exact alternatives_mem.mpr ⟨supported_exact closed |>.mpr ey,fun h => vy (Subtype.ext h)⟩
  · intro narrow v seen
    let base : Node g.1 := ⟨v,List.mem_toFinset.mpr seen⟩
    apply len_le_one_of_unique (List.nodup_dedup _)
    intro a ha b hb
    obtain ⟨aHit,aDiff⟩ := alternatives_mem.mp ha
    obtain ⟨bHit,bDiff⟩ := alternatives_mem.mp hb
    have reaches (x : Nat) (hit : (v,x) ∈ supported g) : x ∈ g.1.toFinset :=
      List.mem_toFinset.mpr (closed.1 _ (List.mem_filter.mp hit).1).2
    let x : Node g.1 := ⟨a,reaches a aHit⟩
    let y : Node g.1 := ⟨b,reaches b bHit⟩
    exact congrArg Subtype.val (narrow base x y (fun h => aDiff (congrArg Subtype.val h))
      (fun h => bDiff (congrArg Subtype.val h)) (supported_exact closed |>.mp aHit) (supported_exact closed |>.mp bHit))

theorem compress_detects {g : Graph} (closed : Closed g) :
    (compress g).isSome = true ↔ AtMostOneOther (arc g) := by
  rw [← width_check closed]
  cases h : overflow (groups g) <;> simp [compress,h]

theorem compress_permutation {g : Graph} (closed : Closed g) {output : Edges}
    (found : compress g = some output) :
    ∃ step : Perm (Node g.1), (∀ v, (v.val,(step v).val) ∈ output) ∧
      (∀ v, Allowed (arc g) v (step v)) ∧
      ∀ v w, Allowed (arc g) v w → w = v ∨ w = step v := by
  classical
  have narrow := (compress_detects closed).mp (by simp [found])
  have exactOutput : output = proposed (groups g) := by
    simpa [compress,(width_check closed).mpr narrow] using found.symm
  let choices (v : Node g.1) := alternatives (supported g) v.val
  have fits (v : Node g.1) : (choices v).headD v.val ∈ g.1.toFinset := by
    cases values : choices v with
    | nil => simp [v.property]
    | cons w tail =>
      have selected : w ∈ choices v := by simp [values]
      have used := (alternatives_mem.mp selected).1
      exact List.mem_toFinset.mpr (closed.1 _ (List.mem_filter.mp used).1).2
  let step (v : Node g.1) : Node g.1 := ⟨(choices v).headD v.val,fits v⟩
  have acceptable (v : Node g.1) : Allowed (arc g) v (step v) := by
    cases values : choices v with
    | nil =>
      have same : step v = v := Subtype.ext (by simp [step,values])
      rw [same]
      exact ⟨closed.2 _ (List.mem_toFinset.mp v.property),.refl⟩
    | cons w tail =>
      have selected : (step v).val ∈ choices v := by simp [step,values]
      exact (supported_exact closed).mp (alternatives_mem.mp selected).1
  have covers (v w : Node g.1) (accepted : Allowed (arc g) v w) : w = v ∨ w = step v := by
    by_cases stays : w = v
    · exact Or.inl stays
    have names : w.val ∈ choices v := alternatives_mem.mpr
      ⟨(supported_exact closed).mpr accepted,fun h => stays (Subtype.ext h)⟩
    cases values : choices v with
    | nil => simp [values] at names
    | cons x tail =>
      have chosen : step v ≠ v := by
        have head : x ∈ choices v := by simp [values]
        have diff := (alternatives_mem.mp head).2
        exact fun stay => diff (by simpa [step,values] using congrArg Subtype.val stay)
      exact Or.inr (narrow v w (step v) stays chosen accepted (acceptable v))
  let permutation := Equiv.ofBijective step
    (step_bijective (fun v => closed.2 _ (List.mem_toFinset.mp v.property)) step acceptable covers)
  refine ⟨permutation,fun v => ?_,acceptable,covers⟩
  rw [exactOutput]
  have inside : (v.val,choices v) ∈ groups g := List.mem_map_of_mem (List.mem_toFinset.mp v.property)
  exact List.mem_map_of_mem inside

end CanonicalResidual.SignedChoice.CyclicSupport
