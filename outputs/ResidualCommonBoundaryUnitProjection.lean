import ResidualGuardedPrivateEnvelopeNative
import BinaryCoreSummary
import ResidualSeedDomainImplicationCover

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitProjection

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build)
open GuardedCoreProjection (Projects)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ProjectedPins.Shared (compatible)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
  (check_model)

set_option maxHeartbeats 1300000

abbrev Lit := Literal Nat
abbrev Query := CNF Nat × List Nat

def live (o : Oracle) (names : List Nat) : Clause Nat :=
  (BinaryCoreSummary.literals names).filter fun l => compatible o l l

def pairOK (o : Oracle) (l r : Lit) : Bool := (l.1 == r.1) || compatible o l r

def freeMixing (o : Oracle) (ls : Clause Nat) : Bool :=
  ls.all fun l => ls.all (pairOK o l)

def test (o : Oracle) (names : List Nat) : Bool := o.1 || freeMixing o (live o names)

def units (o : Oracle) (names : List Nat) : CNF Nat :=
  if o.1 then [[]]
  else ((BinaryCoreSummary.literals names).filter fun l => !compatible o l l).map fun l => [l.negate]

def run (q : Query) : Option (CNF Nat) :=
  let o := build q.1
  if test o q.2 then some (units o q.2) else none

theorem units_width {o : Oracle} {names : List Nat} {r : Clause Nat} (used : r ∈ units o names) :
    r.length ≤ 1 := by
  unfold units at used
  split at used
  · obtain rfl := List.mem_singleton.mp used
    decide
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
    rfl

theorem units_scope {o : Oracle} {names : List Nat} {r : Clause Nat} (used : r ∈ units o names) :
    ∀ l ∈ r, l.1 ∈ names := by
  unfold units at used
  split at used
  · obtain rfl := List.mem_singleton.mp used
    simp
  · obtain ⟨l,h,rfl⟩ := List.mem_map.mp used
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact (BinaryCoreSummary.mem_literals names l).mp (List.mem_filter.mp h).1

theorem units_length (o : Oracle) (names : List Nat) :
    (units o names).length ≤ max 1 (2*names.length) := by
  unfold units
  split
  · exact Nat.le_max_left _ _
  · rw [List.length_map]
    have count : (BinaryCoreSummary.literals names).length = 2*names.length := by
      induction names with
      | nil => rfl
      | cons v ns ih => simp [BinaryCoreSummary.literals]; omega
    exact (List.length_filter_le ..).trans (count ▸ Nat.le_max_right _ _)

private theorem negate_test (a : Nat → Bool) (l : Lit) :
    Literal.eval a l.negate = true ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,s⟩
  cases s <;> cases h : a v <;> simp [Std.Sat.Literal.negate,Literal.eval,h]

theorem units_live {o : Oracle} (ok : o.1 = false) {names : List Nat} {a : Nat → Bool} :
    (units o names).eval a = true ↔
      ∀ v ∈ names, compatible o (v,a v) (v,a v) = true := by
  rw [units,ite_eq_right (by simp [ok]),CNF.eval_eq_true_iff]
  simp only [List.forall_mem_map]
  constructor
  · intro good v hv
    by_contra bad
    have excluded : (v,a v) ∈ (BinaryCoreSummary.literals names).filter (fun l => !compatible o l l) :=
      List.mem_filter.mpr ⟨(BinaryCoreSummary.mem_literals _ _).mpr hv,by simpa using bad⟩
    have model := good (v,a v) excluded
    have hit : Literal.eval a (Std.Sat.Literal.negate (v,a v)) = true := by
      simp [Clause.eval_cons,Clause.eval_nil] at model
    exact (negate_test a (v,a v)).mp hit rfl
  · intro good l used
    obtain ⟨listed,forbidden⟩ := List.mem_filter.mp used
    have named := (BinaryCoreSummary.mem_literals _ _).mp listed
    have mismatch : a l.1 ≠ l.2 := by
      intro eq
      have same : (l.1,a l.1) = l := Prod.ext rfl eq
      have lives := good l.1 named
      rw [same] at lives
      simp [lives] at forbidden
    have yes := (negate_test a l).mpr mismatch
    simpa [Clause.eval_cons,Clause.eval_nil] using yes

theorem pin_model {f : CNF Nat} (binary : ∀ c ∈ f, c.length ≤ 2)
    (alive : (build f).1 = false) {l : Lit} (can : compatible (build f) l l = true) :
    ∃ a : Nat → Bool, f.eval a = true ∧ a l.1 = l.2 := by
  have checked : ProjectedPins.Shared.check (build f) [l] = true := by
    simp [ProjectedPins.Shared.check,alive,can]
  obtain ⟨a,model,pins⟩ := (check_model binary [l]).mp checked
  exact ⟨a,model,pins l (List.mem_singleton_self _)⟩

theorem compatible_from_model {f : CNF Nat} (binary : ∀ c ∈ f, c.length ≤ 2)
    {a : Nat → Bool} (model : f.eval a = true) {l r : Lit} (hl : a l.1 = l.2) (hr : a r.1 = r.2) :
    compatible (build f) l r = true := by
  have both := (check_model binary [l,r]).mpr ⟨a,model,fun t seen =>
    (List.mem_pair.mp seen).elim (fun eq => eq.symm ▸ hl) (fun eq => eq.symm ▸ hr)⟩
  have tests := (Bool.and_eq_true_iff.mp both).2
  exact List.all_eq_true.mp (List.all_eq_true.mp tests l (by simp)) r (by simp)

private theorem clear_model {o : Oracle} {ls : Clause Nat} (yes : freeMixing o ls = true)
    {l r : Lit} (hl : l ∈ ls) (hr : r ∈ ls) (apart : l.1 ≠ r.1) :
    compatible o l r = true := by
  have hit := List.all_eq_true.mp (List.all_eq_true.mp yes l hl) r hr
  simpa [pairOK,apart] using hit

theorem units_exact {f : CNF Nat} {names : List Nat} (binary : ∀ c ∈ f, c.length ≤ 2)
    (ok : test (build f) names = true) (a : Nat → Bool) :
    (units (build f) names).eval a = true ↔ Projects f names a := by
  cases dead : (build f).1 with
  | true =>
    have no := (GuardImplicationTable.conflict_exact binary).mp dead
    constructor
    · simp [units,dead,CNF.eval_cons,Clause.eval_nil]
    · rintro ⟨b,model,_⟩
      exact (no ⟨b,model⟩).elim
  | false =>
    have free : freeMixing (build f) (live (build f) names) = true := by simpa [test,dead] using ok
    rw [units_live dead]
    constructor
    · intro unitModel
      let pins := names.map fun v => (v,a v)
      have located {l : Lit} (used : l ∈ pins) : l.1 ∈ names ∧ a l.1 = l.2 := by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
        exact ⟨hv,rfl⟩
      have actual {l : Lit} (used : l ∈ pins) : compatible (build f) l l = true := by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
        exact unitModel v hv
      have listed {l : Lit} (used : l ∈ pins) : l ∈ live (build f) names :=
        List.mem_filter.mpr ⟨(BinaryCoreSummary.mem_literals _ _).mpr (located used).1,actual used⟩
      have checked : ProjectedPins.Shared.check (build f) pins = true := by
        refine Bool.and_eq_true_iff.mpr ⟨by simp [dead],List.all_eq_true.mpr ?_⟩
        intro l hl
        apply List.all_eq_true.mpr
        intro r hr
        by_cases same : l.1 = r.1
        · have exact : l = r := Prod.ext same (by rw [← (located hl).2,← (located hr).2,same])
          subst r
          exact actual hl
        · exact clear_model free (listed hl) (listed hr) same
      obtain ⟨b,model,agree⟩ := (check_model binary pins).mp checked
      exact ⟨b,model,fun v hv => agree (v,a v) (List.mem_map_of_mem hv)⟩
    · rintro ⟨b,model,same⟩ v hv
      exact compatible_from_model binary model (same v hv) (same v hv)

private theorem unit_mix {g : CNF Nat} (narrow : ∀ c ∈ g, c.length ≤ 1)
    {a b c : Nat → Bool} (first : g.eval a = true) (second : g.eval b = true)
    (mix : ∀ v, c v = a v ∨ c v = b v) : g.eval c = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have len := narrow r hr
  have left := (CNF.eval_eq_true_iff ..).mp first r hr
  have right := (CNF.eval_eq_true_iff ..).mp second r hr
  rcases r with _ | ⟨l,_ | ⟨m,rest⟩⟩
  · exact left
  · have same (w : Nat → Bool) (eq : c l.1 = w l.1) : Clause.eval c [l] = Clause.eval w [l] :=
      Clause.eval_congr (fun q h => (List.mem_singleton.mp h).symm ▸ eq)
    exact (mix l.1).elim (fun eq => (same a eq).trans left) (fun eq => (same b eq).trans right)
  · simp at len

theorem test_complete {f g : CNF Nat} {names : List Nat} (binary : ∀ c ∈ f, c.length ≤ 2)
    (narrow : ∀ c ∈ g, c.length ≤ 1) (same : ∀ a, g.eval a = true ↔ Projects f names a) :
    test (build f) names = true := by
  cases dead : (build f).1 with
  | true => simp [test,dead]
  | false =>
    rw [test,dead,Bool.false_or]
    apply List.all_eq_true.mpr
    intro l hl
    apply List.all_eq_true.mpr
    intro r hr
    by_cases equal : l.1 = r.1
    · simp [pairOK,equal]
    · have hl' := List.mem_filter.mp hl
      have hr' := List.mem_filter.mp hr
      obtain ⟨a,ha,valueL⟩ := pin_model binary dead hl'.2
      obtain ⟨b,hb,valueR⟩ := pin_model binary dead hr'.2
      let c := Function.update b l.1 l.2
      have mix : ∀ v, c v = a v ∨ c v = b v := by
        intro v
        by_cases eq : v = l.1
        · subst v
          exact .inl ((Function.update_self ..).trans valueL.symm)
        · exact .inr (Function.update_of_ne eq ..)
      have coreGood := unit_mix narrow ((same a).mpr ⟨a,ha,fun _ _ => rfl⟩)
        ((same b).mpr ⟨b,hb,fun _ _ => rfl⟩) mix
      obtain ⟨w,model,agree⟩ := (same c).mp coreGood
      have nameL := (BinaryCoreSummary.mem_literals _ _).mp hl'.1
      have nameR := (BinaryCoreSummary.mem_literals _ _).mp hr'.1
      have yes := compatible_from_model binary model
        ((agree l.1 nameL).trans (Function.update_self ..))
        ((agree r.1 nameR).trans ((Function.update_of_ne (Ne.symm equal) ..).trans valueR))
      simp [pairOK,yes]

theorem test_iff_unit_projection {f : CNF Nat} (binary : ∀ c ∈ f, c.length ≤ 2) (names : List Nat) :
    test (build f) names = true ↔ ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 1) ∧
      ∀ a, g.eval a = true ↔ Projects f names a := by
  constructor
  · intro selected
    exact ⟨units (build f) names,fun _ => units_width,units_exact binary selected⟩
  · rintro ⟨g,width,same⟩
    exact test_complete binary width same

theorem rejected_pair {f : CNF Nat} {names : List Nat} (binary : ∀ c ∈ f, c.length ≤ 2)
    (no : test (build f) names = false) :
    ∃ l r : Lit, l.1 ∈ names ∧ r.1 ∈ names ∧ l.1 ≠ r.1 ∧
      (∃ a : Nat → Bool, f.eval a = true ∧ a l.1 = l.2) ∧
      (∃ a : Nat → Bool, f.eval a = true ∧ a r.1 = r.2) ∧
      ¬ ∃ a : Nat → Bool, f.eval a = true ∧ a l.1 = l.2 ∧ a r.1 = r.2 := by
  have left : (build f).1 = false := by
    cases h : (build f).1 <;> simp_all [test]
  have notFree : freeMixing (build f) (live (build f) names) = false := by
    simpa [test,left] using no
  obtain ⟨l,usedL,miss⟩ := List.all_eq_false.mp notFree
  have row : (live (build f) names).all (pairOK (build f) l) = false := Bool.eq_false_iff.mpr miss
  obtain ⟨r,usedR,blocked⟩ := List.all_eq_false.mp row
  obtain ⟨seenL,canL⟩ := List.mem_filter.mp usedL
  obtain ⟨seenR,canR⟩ := List.mem_filter.mp usedR
  refine ⟨l,r,(BinaryCoreSummary.mem_literals _ _).mp seenL,(BinaryCoreSummary.mem_literals _ _).mp seenR,
    fun equal => blocked (by simp [pairOK,equal]),pin_model binary left canL,pin_model binary left canR,?_⟩
  rintro ⟨a,model,vl,vr⟩
  exact blocked (by simp [pairOK,compatible_from_model binary model vl vr])

theorem run_exact {q : Query} {g : CNF Nat} (binary : ∀ c ∈ q.1, c.length ≤ 2)
    (hit : run q = some g) :
    (∀ r ∈ g, r.length ≤ 1 ∧ ∀ l ∈ r, l.1 ∈ q.2) ∧
    ∀ a, g.eval a = true ↔ Projects q.1 q.2 a := by
  unfold run at hit
  dsimp only at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact ⟨fun _ h => ⟨units_width h,units_scope h⟩,units_exact binary (by assumption)⟩
  · contradiction

#print axioms units_length
#print axioms units_exact
#print axioms test_iff_unit_projection
#print axioms rejected_pair
#print axioms run_exact

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitProjection
