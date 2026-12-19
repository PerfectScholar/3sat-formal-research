import ResidualBinaryTorsoUnitConsequences

/-! One representative of each minimal class of mutually entailing units suffices.
Among sublists of a feasible list of requested units, its cardinality is optimal. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.MinimumUnits

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact clauseCheck_poly)
open UnitConsequences (Forces single_unit_iff)

set_option maxHeartbeats 1650000

abbrev Implies (f : CNF Nat) (p q : Literal Nat) : Prop := Forces f [p] q

def key (l : Literal Nat) : Nat := 2 * l.1 + (if l.2 then 1 else 0)

theorem key_injective : Function.Injective key := by
  rintro ⟨u,a⟩ ⟨v,b⟩ equal
  have addresses : u = v := by
    cases a <;> cases b <;> simp [key] at equal <;> omega
  subst v
  cases a <;> cases b <;> simp_all [key]

def Earlier (f : CNF Nat) (p q : Literal Nat) : Prop :=
  Implies f p q ∧ (¬ Implies f q p ∨ key p < key q)

private theorem self_link (f : CNF Nat) (p : Literal Nat) : Implies f p p :=
  fun _ _ values => values p List.mem_cons_self

private theorem link_trans {f : CNF Nat} {p q r : Literal Nat} (pq : Implies f p q) (qr : Implies f q r) :
    Implies f p r := by
  intro a model fixed
  apply qr a model
  intro l used
  rw [List.mem_singleton.mp used]
  exact pq a model fixed

theorem earlier_irrefl (f : CNF Nat) (p : Literal Nat) : ¬ Earlier f p p := by
  rintro ⟨_,contra | order⟩
  · exact contra (self_link f p)
  · exact (Nat.lt_irrefl _) order

theorem earlier_trans {f : CNF Nat} {p q r : Literal Nat} (first : Earlier f p q) (next : Earlier f q r) :
    Earlier f p r := by
  refine ⟨link_trans first.1 next.1,?_⟩
  by_cases back : Implies f r p
  · exact .inr (Nat.lt_trans (first.2.resolve_left (fun no => no (link_trans next.1 back)))
      (next.2.resolve_left (fun no => no (link_trans back first.1))))
  · exact .inl back

def unconditional (o : GuardImplicationTable.Oracle) (q : Literal Nat) : Bool := clauseCheck o [q]

def before (o : GuardImplicationTable.Oracle) (p q : Literal Nat) : Bool :=
  GuardImplicationTable.precedes o p q &&
    (!GuardImplicationTable.precedes o q p || decide (key p < key q))

private theorem unconditional_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (q : Literal Nat) :
    unconditional (GuardImplicationTable.build f) q = true ↔ Forces f [] q := by
  rw [unconditional,clauseCheck_exact width _ (by simp)]
  simp [Forces,Holds,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem link_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (p q : Literal Nat) :
    GuardImplicationTable.precedes (GuardImplicationTable.build f) p q = true ↔ Implies f p q := by
  rw [GuardImplicationTable.precedes_exact width]
  simp [GuardAnchorOrder.Precedes,Forces,Holds,Literal.eval]

theorem before_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (p q : Literal Nat) :
    before (GuardImplicationTable.build f) p q = true ↔ Earlier f p q := by
  simp only [before,Bool.and_eq_true_iff,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,Earlier,
    ← Bool.not_eq_true,link_exact width]

def basis (p : GuardImplicationTable.Oracle × Clause Nat) : Clause Nat :=
  p.2.dedup.filter fun q => !unconditional p.1 q && !(p.2.any (fun l => before p.1 l q))

theorem basis_spec {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (k : Clause Nat) (q : Literal Nat) :
    q ∈ basis (GuardImplicationTable.build f,k) ↔
      q ∈ k ∧ ¬ Forces f [] q ∧ ∀ p ∈ k,¬ Earlier f p q := by
  simp only [basis,List.mem_filter,List.mem_dedup,Bool.and_eq_true_iff,Bool.not_eq_true',
    ← Bool.not_eq_true,unconditional_exact width,List.any_eq_true,before_exact width,not_exists,not_and]

theorem basis_subset (o : GuardImplicationTable.Oracle) (k : Clause Nat) : basis (o,k) ⊆ k :=
  fun _ used => List.mem_dedup.mp (List.mem_filter.mp used).1

theorem basis_nodup (o : GuardImplicationTable.Oracle) (k : Clause Nat) : (basis (o,k)).Nodup :=
  (List.nodup_dedup _).filter _

private theorem list_minimal {α : Type} {r : α → α → Prop} (irr : ∀ x,¬ r x x)
    (trans : ∀ {a b c},r a b → r b c → r a c) (xs : List α) (some : xs ≠ []) :
    ∃ x ∈ xs,∀ y ∈ xs,¬ r y x := by
  classical
  induction xs with
  | nil => exact (some rfl).elim
  | cons head tail ih =>
    by_cases empty : tail = []
    · subst tail
      exact ⟨head,List.mem_cons_self,fun y used => (List.mem_singleton.mp used) ▸ irr head⟩
    obtain ⟨x,inside,minimal⟩ := ih empty
    by_cases earlier : r head x
    · refine ⟨head,List.mem_cons_self,fun y used smaller => ?_⟩
      rcases List.mem_cons.mp used with rfl | inTail
      · exact irr y smaller
      · exact minimal y inTail (trans smaller earlier)
    · refine ⟨x,List.mem_cons_of_mem _ inside,fun y used smaller => ?_⟩
      rcases List.mem_cons.mp used with rfl | inTail
      · exact earlier smaller
      · exact minimal y inTail smaller

private theorem conditional_source {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (k : Clause Nat) {q : Literal Nat} (used : q ∈ k) (conditional : ¬ Forces f [] q) :
    ∃ p ∈ basis (GuardImplicationTable.build f,k),Implies f p q := by
  classical
  let pool := k.filter (fun l => decide (Implies f l q))
  have nonempty : pool ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨used,decide_eq_true (self_link f q)⟩)
  obtain ⟨p,inside,bottom⟩ := list_minimal (earlier_irrefl f) (@earlier_trans f) pool nonempty
  obtain ⟨inK,seen⟩ := List.mem_filter.mp inside
  have supplies : Implies f p q := of_decide_eq_true seen
  have own : ¬ Forces f [] p := by
    intro unconditional
    apply conditional
    intro a model blank
    apply supplies a model
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact unconditional a model blank
  refine ⟨p,(basis_spec width k p).mpr ⟨inK,own,?_⟩,supplies⟩
  intro l present old
  have reference : l ∈ pool := List.mem_filter.mpr ⟨present,decide_eq_true (link_trans old.1 supplies)⟩
  exact bottom l reference old

theorem basis_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    (k : Clause Nat) {a : Nat → Bool} (model : f.eval a = true) :
    Holds (basis (GuardImplicationTable.build f,k)) a ↔ Holds k a := by
  classical
  constructor
  · intro saved q used
    by_cases yes : Forces f [] q
    · exact yes a model (fun _ h => (List.not_mem_nil h).elim)
    · obtain ⟨p,inside,supplies⟩ := conditional_source width k used yes
      apply supplies a model
      intro l used
      rw [List.mem_singleton.mp used]
      exact saved p inside
  · exact fun all l used => all l (basis_subset _ _ used)

theorem basis_minimum {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {k : Clause Nat}
    (feasible : UnitConsequences.Feasible f k) {h : Clause Nat} (subset : h ⊆ k)
    (enough : ∀ a : Nat → Bool,f.eval a = true → Holds h a → Holds k a) :
    (basis (GuardImplicationTable.build f,k)).length ≤ h.length := by
  classical
  let reps := basis (GuardImplicationTable.build f,k)
  have survives : UnitConsequences.Feasible f h := by
    obtain ⟨a,model,known⟩ := feasible
    exact ⟨a,model,fun l used => known l (subset used)⟩
  have witnesses (p : Literal Nat) (used : p ∈ reps) : ∃ l ∈ h,Implies f l p := by
    obtain ⟨source,conditional,_⟩ := (basis_spec width k p).mp used
    have result : Forces f h p := fun a model fixed => enough a model fixed p source
    exact ((single_unit_iff width survives p).mp result).resolve_left conditional
  let pick (p : Literal Nat) := if used : p ∈ reps then Classical.choose (witnesses p used) else p
  have facts (p : Literal Nat) (used : p ∈ reps) :
      pick p ∈ h ∧ Implies f (pick p) p := by
    simpa only [pick,dite_eq_left used] using Classical.choose_spec (witnesses p used)
  have backwards (p : Literal Nat) (used : p ∈ reps) : Implies f p (pick p) := by
    by_contra no
    obtain ⟨_,_,minima⟩ := (basis_spec width k p).mp used
    exact minima (pick p) (subset (facts p used).1) ⟨(facts p used).2,.inl no⟩
  have distinct : Set.InjOn pick (↑reps.toFinset : Set (Literal Nat)) := by
    intro p hp q hq equal
    have inP : p ∈ reps := List.mem_toFinset.mp hp
    have inQ : q ∈ reps := List.mem_toFinset.mp hq
    have pq := link_trans (backwards p inP) (equal.symm ▸ (facts q inQ).2 : Implies f (pick p) q)
    have qp := link_trans (backwards q inQ) (equal ▸ (facts p inP).2 : Implies f (pick q) p)
    obtain ⟨pK,_,noP⟩ := (basis_spec width k p).mp inP
    obtain ⟨qK,_,noQ⟩ := (basis_spec width k q).mp inQ
    have lower : ¬ key p < key q := fun h => noQ p pK ⟨pq,.inr h⟩
    have upper : ¬ key q < key p := fun h => noP q qK ⟨qp,.inr h⟩
    exact key_injective (Nat.le_antisymm (Nat.le_of_not_gt upper) (Nat.le_of_not_gt lower))
  have toH : Set.MapsTo pick (↑reps.toFinset : Set (Literal Nat)) (↑h.toFinset : Set (Literal Nat)) :=
    fun p used => List.mem_toFinset.mpr (facts p (List.mem_toFinset.mp used)).1
  have cards := (Finset.card_le_card_of_injOn pick toH distinct).trans (List.toFinset_card_le h)
  change reps.length ≤ h.length
  rwa [List.toFinset_card_of_nodup (basis_nodup _ _)] at cards

def minimum (p : CNF Nat × Clause Nat) : Option (Clause Nat) :=
  let data := (GuardImplicationTable.build p.1,p.2)
  if UnitConsequences.rejects data then none else some (basis data)

theorem minimum_none_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (k : Clause Nat) :
    minimum (f,k) = none ↔ ¬ UnitConsequences.Feasible f k := by
  rw [← UnitConsequences.rejects_exact width]
  cases h : UnitConsequences.rejects (GuardImplicationTable.build f,k) <;> simp [minimum,h]

theorem minimum_some {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {k b : Clause Nat}
    (out : minimum (f,k) = some b) :
    UnitConsequences.Feasible f k ∧ b ⊆ k ∧
      (∀ a : Nat → Bool,f.eval a = true → (Holds b a ↔ Holds k a)) ∧
      (∀ h : Clause Nat,h ⊆ k → (∀ a : Nat → Bool,f.eval a = true → Holds h a → Holds k a) →
        b.length ≤ h.length) := by
  have good : UnitConsequences.Feasible f k := by
    by_contra bad
    have denied := (minimum_none_iff width k).mpr bad
    rw [out] at denied
    cases denied
  have clear : UnitConsequences.rejects (GuardImplicationTable.build f,k) = false :=
    Bool.eq_false_iff.mpr (fun h => (UnitConsequences.rejects_exact width k).mp h good)
  have exactBasis : basis (GuardImplicationTable.build f,k) = b := by simpa [minimum,clear] using out
  subst b
  exact ⟨good,basis_subset _ _,fun _ => basis_exact width k,fun _ => basis_minimum width good⟩

section Native

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := GuardImplicationTable.encOracle
private abbrev K := encPair Q R
private abbrev V := encPair L L
private abbrev E := encPair K L

private theorem key_poly : ComputableInPolyTime key L N :=
  binary_add' (binary_mul' (const 2) (fst N B)) ((snd N B).ite (const 1) (const 0))

private theorem unconditional_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Literal Nat =>
    unconditional p.1 p.2) (encPair Q L) B :=
  clauseCheck_poly.comp ((fst Q L).prod (cons' (snd Q L) (const [])))

theorem before_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Literal Nat × Literal Nat =>
    before p.1 p.2.1 p.2.2) (encPair Q V) B := by
  let pair := snd Q V
  let oracle := fst Q V
  have forward := GuardImplicationTable.precedes_poly
  have backward := GuardImplicationTable.precedes_poly.comp (oracle.prod (pair.snd'.prod pair.fst'))
  have smaller := binary_lt' (key_poly.comp pair.fst') (key_poly.comp pair.snd')
  exact bool_and' forward (bool_or' (bool_not.comp backward) smaller)

theorem basis_poly : ComputableInPolyTime basis K R := by
  let outer := fst K L
  let q := snd K L
  have free := unconditional_poly.comp (outer.fst'.prod q)
  let context := fst E L
  have old := anyWithInput
    (test := fun (p : (GuardImplicationTable.Oracle × Clause Nat) × Literal Nat) l => before p.1.1 l p.2)
    outer.snd' (before_poly.comp (context.fst'.fst'.prod ((snd E L).prod context.snd')))
  exact filterWithInput ((AutarkyProfile.dedup_poly L).comp (snd Q R))
    (bool_and' (bool_not.comp free) (bool_not.comp old))

theorem minimum_poly : ComputableInPolyTime minimum (encPair C R) (encOption R) :=
  (UnitConsequences.rejects_poly.ite (const none) ((optionSome R).comp basis_poly)).comp
    ((GuardImplicationTable.build_poly.comp (fst C R)).prod (snd C R))

end Native

private def testBase (paired : Bool) : CNF Nat :=
  [[(0,false),(if paired then 1 else 2,true)],[(1,false),(if paired then 0 else 2,true)],
    [(1,false),(2,true)],[(3,true)]]

private def testUnits : Clause Nat := [(2,true),(1,true),(3,true),(0,true),(1,true),(4,false)]

theorem coalesced_and_independent_sources :
    minimum (testBase true,testUnits) = some [(0,true),(4,false)] ∧
    minimum (testBase false,testUnits) = some [(0,true),(1,true),(4,false)] ∧
    minimum (testBase true,(0,false) :: testUnits) = none := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.MinimumUnits
