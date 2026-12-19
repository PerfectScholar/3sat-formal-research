import AutarkyProjection

/-! Use certified projection to omit covered branches in the component worklist. -/
namespace AutarkyConflictSearch

open AutarkyWidth AmortizedBitSearch SharedResidualSearch Cslib Cslib.Complexity Cslib.Logic.PL Finset

/-- Charge one closure for the difference and one for each row of each
    attempted certificate. The schedule may skip tests after a failure. -/
def projectionAllowance (f : CNF Nat) : Nat := f.length + 1

abbrev ChargedProjection := Finset Nat → Finset Nat → Bool × Nat

def plainProjectionCheck (f : CNF Nat) : ChargedProjection :=
  fun source target => (projectionCheck f source target, projectionAllowance f)

def projectionPruneWith (check : ChargedProjection) : List (Finset Nat) → List (Finset Nat) × Nat
  | [a, b] =>
    let first := check b a
    if first.1 then ([a], first.2)
    else
      let second := check a b
      (if second.1 then [b] else [a, b], first.2 + second.2)
  | other => (other, 0)

abbrev projectionPrune (f : CNF Nat) := projectionPruneWith (plainProjectionCheck f)

theorem projectionPruneWith_pair (check : ChargedProjection) (a b : Finset Nat) :
    (projectionPruneWith check [a, b]).1 =
      if (check b a).1 then [a] else if (check a b).1 then [b] else [a, b] := by
  by_cases intoFirst : (check b a).1 = true <;> simp [projectionPruneWith, intoFirst]

theorem projectionPruneWith_sublist (check : ChargedProjection) :
    ∀ options, List.Sublist (projectionPruneWith check options).1 options
  | [] => .refl _
  | [a] => .refl _
  | [a, b] => by
    rw [projectionPruneWith_pair]
    by_cases intoFirst : (check b a).1 = true
    · simp [intoFirst]
    · by_cases intoSecond : (check a b).1 = true <;> simp [intoFirst, intoSecond, List.Sublist.refl]
  | a :: b :: c :: rest => .refl _

private theorem projectionPruneWith_witness (f : CNF Nat) (check : ChargedProjection)
    (sound : ∀ {a b}, (check a b).1 = true → Feasible f a → Feasible f b) :
    ∀ options, HasWitness (Feasible f) (projectionPruneWith check options).1 ↔ HasWitness (Feasible f) options
  | [] => Iff.rfl
  | [a] => Iff.rfl
  | [a, b] => by
    have both : HasWitness (Feasible f) [a, b] ↔ Feasible f a ∨ Feasible f b := by
      rw [hasWitnessCons, hasWitnessCons]
      simp [HasWitness]
    rw [projectionPruneWith_pair]
    by_cases intoFirst : (check b a).1 = true
    · simp only [intoFirst, ite_true]
      rw [both, hasWitnessCons]
      have cover := sound intoFirst
      simp only [HasWitness, List.not_mem_nil, false_and, exists_false, or_false]
      exact ⟨Or.inl, fun h => h.elim id cover⟩
    · by_cases intoSecond : (check a b).1 = true
      · simp only [intoFirst, intoSecond, Bool.false_eq_true, ite_false, ite_true]
        rw [both, hasWitnessCons]
        have cover := sound intoSecond
        simp only [HasWitness, List.not_mem_nil, false_and, exists_false, or_false]
        exact ⟨Or.inr, fun h => h.elim cover id⟩
      · simp [intoFirst, intoSecond]
  | a :: b :: c :: rest => Iff.rfl

private theorem projectionPruneWith_charge (check : ChargedProjection) (cap : Nat) :
    ∀ options, (∀ a ∈ options, ∀ b ∈ options, (check a b).2 ≤ cap) →
      (projectionPruneWith check options).2 ≤ 2 * cap
  | [] | [_] | _ :: _ :: _ :: _ => fun _ => Nat.zero_le _
  | [a, b] => by
    intro bounds
    have first := bounds b (by simp) a (by simp)
    have second := bounds a (by simp) b (by simp)
    by_cases intoFirst : (check b a).1 = true
    · simp only [projectionPruneWith, intoFirst, ite_true]
      omega
    · simp only [projectionPruneWith, intoFirst, Bool.false_eq_true, ite_false]
      omega

def projectionStepWithCharged (f : CNF Nat) (check : ChargedProjection) (eligible : Finset Nat) :
    Action (Finset Nat) × Nat :=
  match componentStep f eligible with
  | .answer a => (.answer a, 0)
  | .branch children =>
    let pruned := projectionPruneWith check children
    (.branch pruned.1, pruned.2)

def projectionStepWith (f : CNF Nat) (check : ChargedProjection) (eligible : Finset Nat) : Action (Finset Nat) :=
  (projectionStepWithCharged f check eligible).1

theorem projectionStepWith_eq (f : CNF Nat) (check : ChargedProjection) (eligible : Finset Nat) :
    projectionStepWith f check eligible = match componentStep f eligible with
      | .answer a => .answer a
      | .branch children => .branch (projectionPruneWith check children).1 := by
  cases found : componentStep f eligible <;> simp [projectionStepWith, projectionStepWithCharged, found]

abbrev projectionStepCharged (f : CNF Nat) := projectionStepWithCharged f (plainProjectionCheck f)
abbrev projectionStep (f : CNF Nat) := projectionStepWith f (plainProjectionCheck f)

theorem projectionStep_eq (f : CNF Nat) (eligible : Finset Nat) :
    projectionStep f eligible = match componentStep f eligible with
      | .answer a => .answer a
      | .branch children => .branch (projectionPrune f children).1 :=
  projectionStepWith_eq f _ eligible

private theorem projectionBranch {f : CNF Nat} {check : ChargedProjection}
    {eligible : Finset Nat} {children : List (Finset Nat)}
    (step : projectionStepWith f check eligible = .branch children) :
    ∃ prior, componentStep f eligible = .branch prior ∧ (projectionPruneWith check prior).1 = children := by
  rw [projectionStepWith_eq] at step
  cases raw : componentStep f eligible with
  | answer a => simp [raw] at step
  | branch prior => exact ⟨prior, rfl, by simpa [raw] using step⟩

theorem projectionChildWith_subset {f : CNF Nat} {check : ChargedProjection}
    {eligible child : Finset Nat} {children : List (Finset Nat)}
    (step : projectionStepWith f check eligible = .branch children) (used : child ∈ children) :
    child ⊆ eligible := by
  obtain ⟨prior, raw, shape⟩ := projectionBranch step
  rw [← shape] at used
  exact componentChild_subset raw ((projectionPruneWith_sublist check prior).subset used)

theorem projectionChild_subset {f : CNF Nat} {eligible child : Finset Nat} {children : List (Finset Nat)}
    (step : projectionStep f eligible = .branch children) (used : child ∈ children) : child ⊆ eligible :=
  projectionChildWith_subset step used

private theorem sublist_mass_le {Q : Type} (w : Q → Nat) {small large : List Q}
    (sub : List.Sublist small large) : mass w small ≤ mass w large := by
  induction sub with
  | slnil => simp [mass]
  | cons a _ ih => exact ih.trans (Nat.le_add_left _ _)
  | cons_cons a _ ih => exact Nat.add_le_add_left ih _

theorem projectionWith_signature_local_budget (f : CNF Nat) (check : ChargedProjection) (eligible : Finset Nat) :
    1 + mass (signaturePotential f) (projectionStepWith f check eligible).children ≤ signaturePotential f eligible := by
  have budget := component_signature_local_budget f eligible
  rw [projectionStepWith_eq]
  cases step : componentStep f eligible with
  | answer a => simpa [step] using budget
  | branch children =>
    simp only [step, Action.children] at budget
    exact (Nat.add_le_add_left (sublist_mass_le (signaturePotential f)
      (projectionPruneWith_sublist check children)) _).trans budget

theorem projection_signature_local_budget (f : CNF Nat) (eligible : Finset Nat) :
    1 + mass (signaturePotential f) (projectionStep f eligible).children ≤ signaturePotential f eligible :=
  projectionWith_signature_local_budget f _ eligible

private theorem member_le_mass {Q : Type} (w : Q → Nat) {q : Q} {items : List Q} (member : q ∈ items) :
    w q ≤ mass w items := by
  induction items with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

theorem projectionStepWith_certificate (f : CNF Nat) (check : ChargedProjection)
    (sound : ∀ {a b}, (check a b).1 = true → Feasible f a → Feasible f b) :
    Certificate (projectionStepWith f check) (Feasible f) (signaturePotential f) := by
  constructor
  · intro eligible ans step
    rw [projectionStepWith_eq] at step
    cases raw : componentStep f eligible with
    | answer b =>
      have eq : b = ans := by simpa [raw] using step
      subst b
      exact (componentStep_certificate f).answer raw
    | branch _ => simp [raw] at step
  · intro eligible children child step used yes
    exact feasible_mono (projectionChildWith_subset step used) yes
  · intro eligible children step yes
    obtain ⟨prior, raw, shape⟩ := projectionBranch step
    obtain ⟨q, used, works, _⟩ := (componentStep_certificate f).witnessProgress raw yes
    have witness := (projectionPruneWith_witness f check (@sound) prior).mpr ⟨q, used, works⟩
    rw [shape] at witness
    obtain ⟨c, hc, sat⟩ := witness
    have budget := projectionWith_signature_local_budget f check eligible
    rw [step] at budget
    change 1 + mass (signaturePotential f) children ≤ signaturePotential f eligible at budget
    have weight := member_le_mass (signaturePotential f) hc
    exact ⟨c, hc, sat, by omega⟩

theorem projectionStep_certificate (f : CNF Nat) :
    Certificate (projectionStep f) (Feasible f) (signaturePotential f) :=
  projectionStepWith_certificate f (plainProjectionCheck f) (@projectionCheck_feasible f)

theorem projectionExploreWith_correct (f : CNF Nat) (check : ChargedProjection)
    (sound : ∀ {a b}, (check a b).1 = true → Feasible f a → Feasible f b) (eligible : Finset Nat) :
    ∃ answer, explore (projectionStepWith f check) (2 ^ eligible.card) [] [eligible] = some answer ∧
      (answer = true ↔ Feasible f eligible) := by
  have root : eligible ∈ eligible.powerset.toList := by simp
  have budget : eligible.powerset.toList.length ≤ 2 ^ eligible.card := by simp
  apply solveWithKeyBound (projectionStepWith_certificate f check (@sound)) _ _ root _ _ budget
  intro q used children step child member
  exact Finset.mem_toList.mpr (Finset.mem_powerset.mpr
    ((projectionChildWith_subset step member).trans (Finset.mem_powerset.mp (Finset.mem_toList.mp used))))

theorem projectionExplore_correct (f : CNF Nat) (eligible : Finset Nat) :
    ∃ answer, explore (projectionStep f) (2 ^ eligible.card) [] [eligible] = some answer ∧
      (answer = true ↔ Feasible f eligible) :=
  projectionExploreWith_correct f (plainProjectionCheck f) (@projectionCheck_feasible f) eligible

theorem projectionStepWith_charge (f : CNF Nat) (check : ChargedProjection) (eligible : Finset Nat) (cap : Nat)
    (bounded : ∀ a ⊆ eligible, ∀ b ⊆ eligible, (check a b).2 ≤ cap) :
    (projectionStepWithCharged f check eligible).2 ≤ 2 * cap := by
  cases step : componentStep f eligible with
  | answer b => simp [projectionStepWithCharged, step]
  | branch children =>
    rw [projectionStepWithCharged, step]
    exact projectionPruneWith_charge check cap children (fun a ha b hb =>
      bounded a (componentChild_subset step ha) b (componentChild_subset step hb))

theorem projectionStep_charge (f : CNF Nat) (eligible : Finset Nat) :
    (projectionStepCharged f eligible).2 ≤ 2 * projectionAllowance f :=
  projectionStepWith_charge f _ eligible _ (fun _ _ _ _ => le_rfl)

def projectionTraceCharge (f : CNF Nat) (fuel : Nat) (eligible : Finset Nat) : Nat :=
  ((callTrace (projectionStep f) fuel [] [eligible]).map fun s => (projectionStepCharged f s).2).sum

theorem projectionTraceCharge_le (f : CNF Nat) (fuel : Nat) (eligible : Finset Nat) :
    projectionTraceCharge f fuel eligible ≤
      (callTrace (projectionStep f) fuel [] [eligible]).length * (2 * projectionAllowance f) := by
  have charge (states : List (Finset Nat)) :
      (states.map fun s => (projectionStepCharged f s).2).sum ≤ states.length * (2 * projectionAllowance f) := by
    induction states with
    | nil => simp
    | cons s rest ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
        Nat.add_comm (rest.length * (2 * projectionAllowance f))]
      exact Nat.add_le_add (projectionStep_charge f s) ih
  exact charge _

def projectionAutarkyWith (f : CNF Nat) (check : ChargedProjection) : Bool :=
  let parts := componentList f (prepare f (allMarks f))
  parts.any fun c => (explore (projectionStepWith f check) (2 ^ c.card) [] [c]).getD false

theorem projectionAutarkyWith_correct (f : CNF Nat) (check : ChargedProjection)
    (sound : ∀ {a b}, (check a b).1 = true → Feasible f a → Feasible f b) :
    projectionAutarkyWith f check = true ↔ NonemptyAutarky f := by
  have query (c : Finset Nat) :
      (explore (projectionStepWith f check) (2 ^ c.card) [] [c]).getD false = true ↔ Feasible f c := by
    obtain ⟨b, ran, correct⟩ := projectionExploreWith_correct f check (@sound) c
    simpa [ran] using correct
  unfold projectionAutarkyWith
  rw [List.any_eq_true, ← feasible_iff_autarky, ← prepare_sound f (allMarks f), feasible_liveComponents]
  simp only [mem_componentList, query]

abbrev projectionAutarky (f : CNF Nat) := projectionAutarkyWith f (plainProjectionCheck f)

theorem projectionAutarky_correct (f : CNF Nat) : projectionAutarky f = true ↔ NonemptyAutarky f :=
  projectionAutarkyWith_correct f (plainProjectionCheck f) (@projectionCheck_feasible f)

def projectionThreeSAT (f : CNF Nat) : Bool := projectionAutarky (saturateThreeSAT f)

theorem projectionThreeSAT_correct (f : CNF Nat) : projectionThreeSAT f = true ↔ f ∈ ThreeSAT := by
  unfold projectionThreeSAT
  rw [projectionAutarky_correct, ← saturateThreeSAT_correct f]
  have width : ∀ c ∈ saturateThreeSAT f, c.length ≤ 3 :=
    saturate_width _ (fun c hc => ((SupportBlindReduction.reduceThreeSAT_shape f).1 c hc).1.le)
  exact (and_iff_right width).symm

end AutarkyConflictSearch

#print axioms AutarkyConflictSearch.projectionStep_certificate
#print axioms AutarkyConflictSearch.projectionTraceCharge_le
#print axioms AutarkyConflictSearch.projectionThreeSAT_correct
