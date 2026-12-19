import ResidualUnitBankAdaptiveHornLimits

/-! A retained four-clause switch prevents every #1275 leaf test. Rows
connecting it to the rest may use its variables if all their literals agree
with the assignment followed in the lower-bound proof. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SwitchBarrier

open Cslib.Logic.PL
open PhaseJoin.Cofactor.HornBlock
open SemanticSupport
open ParityReach (Edge Mark Reach)
open SignedPropagationSubstitution (rewrite signedValue tautology)
open ProjectionWidth

set_option maxHeartbeats 1300000

abbrev Switch := Nat × Nat × Nat

def names (s : Switch) : List Nat := [s.1,s.2.1,s.2.2]

def rows (s : Switch) : CNF Nat :=
  [[(s.1,true),(s.2.1,true),(s.2.2,true)],[(s.1,true),(s.2.1,false),(s.2.2,true)],
   [(s.1,false),(s.2.1,true),(s.2.2,true)],[(s.1,false),(s.2.1,false),(s.2.2,true)]]

theorem row_names {s : Switch} {r : Clause Nat} (hr : r ∈ rows s) {l : Literal Nat}
    (hl : l ∈ r) : l.1 ∈ names s := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp [names]

theorem row_length {s : Switch} {r : Clause Nat} (hr : r ∈ rows s) : r.length = 3 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

private theorem row_nodup {s : Switch} (distinct : (names s).Nodup) {r : Clause Nat}
    (hr : r ∈ rows s) : r.Nodup := by
  have d : (r.map Prod.fst).Nodup := by
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact distinct
  exact List.Nodup.of_map Prod.fst d

structure Protected (a : Nat → Bool) (f : CNF Nat) (s : Switch) : Prop where
  retained : rows s ⊆ f
  incident : ∀ r ∈ f, (∃ l ∈ r, l.1 ∈ names s) →
    r.length = 3 ∧ ((∀ l ∈ r, l.1 ∈ names s) ∨ (∀ l ∈ r, a l.1 = l.2))

private theorem incident_wide {a : Nat → Bool} {f : CNF Nat} {s : Switch}
    (held : Protected a f s) {r : Clause Nat} (used : r ∈ f)
    (meet : ∃ l ∈ r, l.1 ∈ names s) : r.length = 3 :=
  (held.incident r used meet).1

private theorem untouched {r : Clause Nat} {v : Nat} {b : Bool}
    (apart : ∀ l ∈ r,l.1 ≠ v) :
    (v,b) ∉ r ∧ r.filter (· ≠ (v,!b)) = r := by
  refine ⟨fun h => apart _ h rfl,List.filter_eq_self.mpr fun l used => ?_⟩
  exact decide_eq_true (fun eq => apart l used (congrArg Prod.fst eq))

theorem Protected.restrict {a : Nat → Bool} {f : CNF Nat} {s : Switch} {v : Nat}
    (held : Protected a f s) (away : v ∉ names s) : Protected a (f.restrict v (a v)) s := by
  have stable {r : Clause Nat} (inside : r ∈ rows s) :
      (v,a v) ∉ r ∧ r.filter (· ≠ (v,!(a v))) = r :=
    untouched (fun l used eq => away (eq ▸ row_names inside used))
  constructor
  · intro r hr
    exact CNF.mem_restrict.mpr ⟨r,held.retained hr,(stable hr).1,(stable hr).2⟩
  · intro r hr ⟨l,hl,home⟩
    obtain ⟨source,used,_,rfl⟩ := CNF.mem_restrict.mp hr
    have origin := (List.mem_filter.mp hl).1
    obtain ⟨width,inside | truth⟩ := held.incident source used ⟨l,origin,home⟩
    · have same := (untouched (v := v) (b := a v) (fun l used eq => away (eq ▸ inside l used))).2
      rw [same]
      exact ⟨width,Or.inl inside⟩
    · have noOpposite : (v,!(a v)) ∉ source := by
        intro hit
        have bad : a v = !(a v) := truth _ hit
        cases q : a v <;> simp [q] at bad
      have unchanged : source.filter (· ≠ (v,!(a v))) = source := by
        apply List.filter_eq_self.mpr
        intro l hl
        exact decide_eq_true (fun eq => noOpposite (eq ▸ hl))
      rw [unchanged]
      exact ⟨width,Or.inr truth⟩

theorem Protected.propagate {a : Nat → Bool} {f : CNF Nat} {s : Switch}
    (held : Protected a f s) (model : f.eval a = true) : Protected a f.unitPropagate s := by
  suffices aux : ∀ (fuel : Nat) (g : CNF Nat), Protected a g s → g.eval a = true →
      Protected a (CNF.unitPropagateWithTrailAux fuel g).2 s from aux _ f held model
  intro fuel f held model
  induction fuel generalizing f with
  | zero => exact held
  | succ k ih =>
    cases h : f.findUnit? with
    | none => simpa only [CNF.unitPropagateWithTrailAux,h] using held
    | some l =>
      have used := CNF.mem_of_findUnit?_eq_some h
      have outside : l.1 ∉ names s := by
        intro inside
        have bad := incident_wide held used ⟨l,List.mem_singleton_self l,inside⟩
        simp at bad
      have agrees : a l.1 = l.2 := by
        have yes := (CNF.eval_eq_true_iff ..).mp model [l] used
        simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using yes
      rw [CNF.unitPropagateWithTrailAux,h]
      change Protected a (CNF.unitPropagateWithTrailAux k (f.restrict l.1 l.2)).2 s
      rw [← agrees]
      exact ih _ (held.restrict outside) ((CNF.eval_restrict_of_eq rfl).trans model)

private theorem no_rename {f : CNF Nat} {s : Switch} (all : rows s ⊆ f) :
    ¬ Orientation.Renamable f := by
  rintro ⟨mask,horn⟩
  have good := (CNF.eval_eq_true_iff ..).mp ((Orientation.checks_exact mask f).mpr horn)
  have pairs (a b : Bool) : [(s.1,a),(s.2.1,b)] ∈ Orientation.checks f := by
    apply List.mem_flatMap.mpr
    refine ⟨[(s.1,a),(s.2.1,b),(s.2.2,true)],all ?_,?_⟩
    · cases a <;> cases b <;> simp [rows]
    · simp [Orientation.rowChecks_cons]
  have no := good _ (pairs (!(mask s.1)) (!(mask s.2.1)))
  cases h1 : mask s.1 <;> cases h2 : mask s.2.1 <;>
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,h1,h2] at no

private theorem binary_endpoints {f : CNF Nat} {e : Edge} (hit : e ∈ BinaryQuotient.edges f) :
    e.1 ∈ (SignedSaturation.smallRows f).vars ∧ e.2.1 ∈ (SignedSaturation.smallRows f).vars := by
  let small := SignedSaturation.smallRows f
  let p := BinaryQuotient.background f
  have width : ∀ r ∈ small,r.length ≤ 2 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have on {v : Nat} (active : v ∈ CommonQuotient.active p) : v ∈ small.vars := by
    simpa [p,CommonQuotient.mem_active,BinaryQuotient.background,Unate.names,CNF.mem_distinctVars] using active
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hit).1
  have v := (CommonQuotient.choose_valid (p := p) ⟨width,width⟩ hu).1
  exact ⟨on hu,on v⟩

private theorem isolated_assignment (f : CNF Nat) (es : List Edge) (v : Nat)
    (isolated : ∀ e ∈ es,e.1 ≠ v ∧ e.2.1 ≠ v) :
    HornPair.assignmentAt f es v = (v,false) := by
  have single {t : Mark} (p : Reach es [(v,false)] t) : t = (v,false) := by
    induction p with
    | start used => exact List.mem_singleton.mp used
    | @step l r _ e ih =>
      subst l
      rcases (ParityReach.adjacent_iff ..).mp e with edge | edge
      · exact ((isolated _ edge).1 rfl).elim
      · exact ((isolated _ edge).2 rfl).elim
  have self {t : Mark} (hit : t ∈ HornPair.relative es v) : t = (v,false) :=
    single (HornPair.relative_iff.mp hit)
  have noFlip : (v,true) ∉ HornPair.relative es v := fun hit => by have := self hit; simp at this
  unfold HornPair.assignmentAt
  dsimp only
  cases sel : HornPair.pick (HornPair.relative es v) f.distinctVars with
  | none => simp [noFlip]
  | some u =>
    have hit := List.find?_some (p := HornPair.covered (HornPair.relative es v)) sel
    simp only [HornPair.covered,Bool.or_eq_true,List.contains_iff_mem] at hit
    have eq : u = v := hit.elim (fun h => congrArg Prod.fst (self h)) (fun h => congrArg Prod.fst (self h))
    subst u
    simp [noFlip]

private theorem row_not_tautology {s : Switch} (distinct : (names s).Nodup) {r : Clause Nat}
    (hr : r ∈ rows s) : tautology r = false := by
  have neq : (s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2) ∧ s.2.1 ≠ s.2.2 := by
    simpa [names] using distinct
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [tautology,PropagationRepair.opposite,neq.1.1,neq.1.2,neq.2,
      Ne.symm neq.1.1,Ne.symm neq.1.2,Ne.symm neq.2]

private theorem protected_quotient {a : Nat → Bool} {f : CNF Nat} {s : Switch}
    (held : Protected a f s) (distinct : (names s).Nodup) :
    rows s ⊆ BinaryQuotient.prepare f := by
  have noBinary {v : Nat} (home : v ∈ names s) : v ∉ (SignedSaturation.smallRows f).vars := by
    intro occurs
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp occurs
    obtain ⟨used,small⟩ := List.mem_filter.mp hr
    have short : r.length ≤ 2 := of_decide_eq_true small
    have wide := incident_wide held used ⟨(v,b),hl,home⟩
    omega
  have fixed (v : Nat) (home : v ∈ names s) :
      HornPair.assignmentAt f (BinaryQuotient.edges f) v = (v,false) := by
    apply isolated_assignment
    intro e hit
    have hs := binary_endpoints hit
    exact ⟨fun eq => noBinary home (eq ▸ hs.1),fun eq => noBinary home (eq ▸ hs.2)⟩
  intro r hr
  have localFix (l : Literal Nat) (hl : l ∈ r) :
      SignedPropagationSubstitution.rename (HornPair.assignmentAt f (BinaryQuotient.edges f)) l = id l := by
    rcases l with ⟨v,b⟩
    simp [SignedPropagationSubstitution.rename,fixed v (row_names hr hl),signedValue]
  have same : r.map (SignedPropagationSubstitution.rename (HornPair.assignmentAt f (BinaryQuotient.edges f))) = r := by
    simpa only [List.map_id_fun,id_eq] using List.map_congr_left localFix
  apply List.mem_dedup.mpr
  rw [HornPair.clean,HornPair.quotientWith,rewrite]
  apply List.mem_map.mpr
  refine ⟨r,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,held.retained hr,same⟩,?_⟩,?_⟩
  · simp [row_not_tautology distinct hr]
  · exact List.dedup_eq_self.mpr (row_nodup distinct hr)

theorem Protected.not_leaf {a : Nat → Bool} {f : CNF Nat} {s : Switch}
    (held : Protected a f s) (distinct : (names s).Nodup) : ¬ Leaf f := by
  rintro (width | raw | reduced)
  · have hit : [(s.1,true),(s.2.1,true),(s.2.2,true)] ∈ rows s := by simp [rows]
    have small := width _ (held.retained hit)
    simp at small
  · exact no_rename held.retained raw
  · exact no_rename (protected_quotient held distinct) reduced

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SwitchBarrier
