import ResidualPairCoveredErase
import ResidualProbeTrace

/-! Short-circuiting four-phase coverage with shared certified prefixes. -/
namespace CanonicalResidual.PairPrefixRefute

open Cslib.Logic.PL
open PairProjection (Input outsideRows)
open PairCoveredErase (Query)

def assumptions (r : Clause Nat) : CNF Nat := r.map fun l => [l.negate]

def closes (d : Nat) (f : CNF Nat) (r : Clause Nat) : Bool :=
  CoveredPivot.coveredPair f r || Probe.scan d (f ++ assumptions r)

theorem assumptions_mono {r s : Clause Nat} (sub : r ⊆ s) : assumptions r ⊆ assumptions s := by
  intro c hc
  obtain ⟨l,used,rfl⟩ := List.mem_map.mp hc
  exact List.mem_map.mpr ⟨l,sub used,rfl⟩

theorem closes_mono (d : Nat) (f : CNF Nat) {r s : Clause Nat} (sub : r ⊆ s)
    (ready : closes d f r = true) : closes d f s = true := by
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp ready with byCover | byRefutation
  · apply Or.inl
    apply CoveredPivot.pair_exact.mpr
    rcases CoveredPivot.pair_exact.mp byCover with taut | ⟨c,hc,sc⟩
    · apply Or.inl
      have valid := (SilentPivot.tautology_iff_eval r).mp ((SilentPivot.taut_iff r).mpr taut)
      apply (SilentPivot.taut_iff s).mp
      apply (SilentPivot.tautology_iff_eval s).mpr
      intro a
      obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp (valid a)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub used,yes⟩
    · exact Or.inr ⟨c,hc,fun _ h => sub (sc h)⟩
  · apply Or.inr
    apply (Probe.scan_iff d _).mpr
    apply ((Probe.scan_iff d _).mp byRefutation).mono
    intro c hc
    rcases List.mem_append.mp hc with base | extra
    · exact List.mem_append_left _ base
    · exact List.mem_append_right _ (assumptions_mono sub extra)

private theorem assumptions_eval_of_false (r : Clause Nat) (a : Nat → Bool) (falseRow : r.eval a = false) :
    (assumptions r).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨l,used,rfl⟩ := List.mem_map.mp hc
  have off : l.eval a = false := by
    cases h : l.eval a
    · rfl
    · have rTrue : r.eval a = true := (Clause.eval_eq_true_iff ..).mpr
        ⟨l,used,(Literal.eval_eq_true_iff ..).mp h⟩
      simp [falseRow] at rTrue
  obtain ⟨v,b⟩ := l
  cases b <;> cases atV : a v <;>
    simp_all [Std.Sat.Literal.negate,Literal.eval,Clause.eval_cons,Clause.eval_nil]

theorem closes_sound {d : Nat} {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (ready : closes d f r = true) (model : f.eval a = true) : r.eval a = true := by
  rcases Bool.or_eq_true_iff.mp ready with byCover | byRefutation
  · exact PairCoveredErase.covered_by_sound byCover model
  · cases h : r.eval a
    · exact (Probe.scan_sound byRefutation ⟨a,by
          rw [CNF.eval_append,model,assumptions_eval_of_false r a h]
          rfl⟩).elim
    · rfl

def scan (d : Nat) : Nat → Query → Bool
  | 0, (f,_,acc) => closes d f acc
  | n+1, (f,fs,acc) =>
    if closes d f acc then true
    else (fs.headD [[]]).all fun r => scan d n (f,fs.tail,acc ++ r)

theorem scan_eq_flat (d n : Nat) (f : CNF Nat) (fs : List (CNF Nat)) (acc : Clause Nat) :
    scan d n (f,fs,acc) =
      (JointPhaseCover.disjunction n fs).all (fun r => closes d f (acc ++ r)) := by
  induction n generalizing fs acc with
  | zero => simp [scan,JointPhaseCover.disjunction]
  | succ n ih =>
    cases tested : closes d f acc
    · simp only [scan,tested,Bool.false_eq_true,ite_false,JointPhaseCover.disjunction,CrossingProjection.resolve,
        List.all_flatMap,List.all_map,Function.comp_def,ih,List.append_assoc]
    · simp only [scan,tested,ite_true]
      symm
      exact List.all_eq_true.mpr (fun r _ => closes_mono d f (fun _ h => List.mem_append_left _ h) tested)

theorem scan_extends (d n : Nat) (f : CNF Nat) (fs : List (CNF Nat)) (acc : Clause Nat)
    (prior : PairCoveredErase.scan n (f,fs,acc) = true) : scan d n (f,fs,acc) = true := by
  rw [scan_eq_flat,List.all_eq_true]
  rw [PairCoveredErase.scan_eq,List.all_eq_true] at prior
  exact fun r hr => Bool.or_eq_true_iff.mpr (Or.inl (prior r hr))

def safeAgainst (d : Nat) (base : CNF Nat) (p : Input) : Bool := scan d 4 (base,JointPivot.pool p,[])

def safe (d : Nat) (p : Input) : Bool := safeAgainst d (outsideRows p) p

theorem safe_extends (d : Nat) {p : Input} (prior : PairCoveredErase.safe p = true) : safe d p = true :=
  scan_extends d 4 _ _ _ prior

theorem against_iff_four (d : Nat) (base : CNF Nat) (p : Input) : safeAgainst d base p = true ↔
    ∀ r₀ ∈ PairProjection.phase p false false, ∀ r₁ ∈ PairProjection.phase p false true,
    ∀ r₂ ∈ PairProjection.phase p true false, ∀ r₃ ∈ PairProjection.phase p true true,
      closes d base (r₀ ++ r₁ ++ r₂ ++ r₃) = true := by
  simp only [safeAgainst,scan_eq_flat,JointPivot.pool,JointPhaseCover.disjunction,CrossingProjection.resolve,
    List.headD_cons,List.tail_cons,List.all_flatMap,List.all_map,Function.comp_def,
    List.nil_append,List.append_nil,List.all_eq_true,List.all_cons,List.all_nil,Bool.and_true,List.append_assoc]

theorem against_mono_formula (d : Nat) (base : CNF Nat) {f g : CNF Nat} {p : Nat × Nat}
    (sub : g ⊆ f) (ready : safeAgainst d base (f,p) = true) :
    safeAgainst d base (g,p) = true := by
  apply (against_iff_four d base (g,p)).mpr
  intro r₀ h₀ r₁ h₁ r₂ h₂ r₃ h₃
  exact (against_iff_four d base (f,p)).mp ready
    r₀ (PairCoveredErase.phase_mono sub false false h₀)
    r₁ (PairCoveredErase.phase_mono sub false true h₁)
    r₂ (PairCoveredErase.phase_mono sub true false h₂)
    r₃ (PairCoveredErase.phase_mono sub true true h₃)

theorem against_outside_exact {d : Nat} {base : CNF Nat} {p : Input} (sub : base ⊆ outsideRows p)
    (ready : safeAgainst d base p = true) (a : Nat → Bool) :
    (outsideRows p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  rw [← PairProjection.project_exact p a,PairProjection.project,CNF.eval_append,Bool.and_eq_true]
  refine ⟨fun outside => ⟨outside,?_⟩,And.left⟩
  rw [← JointPivot.pool_eval p a,← JointPhaseCover.disjunction_eval 4 (JointPivot.pool p) (by rfl) a]
  rw [safeAgainst,scan_eq_flat,List.all_eq_true] at ready
  have baseModel : base.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp outside r (sub hr)
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => closes_sound (by simpa using ready r hr) baseModel

theorem outside_exact {d : Nat} {p : Input} (ready : safe d p = true) (a : Nat → Bool) :
    (outsideRows p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true :=
  against_outside_exact (List.Subset.refl _) ready a

/-- Bound on certificate calls. A closed prefix performs one check. If a child fails,
the Boolean scan can stop earlier than the sum accounts for. -/
def calls (d : Nat) : Nat → Query → Nat
  | 0, _ => 1
  | n+1, (f,fs,acc) =>
    if closes d f acc then 1
    else 1 + ((fs.headD [[]]).map fun r => calls d n (f,fs.tail,acc ++ r)).sum

def levelBound (bankSize : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1 + bankSize * levelBound bankSize n

private theorem sum_map_le (rows : CNF Nat) (cost : Clause Nat → Nat) (bound : Nat)
    (fits : ∀ r ∈ rows, cost r ≤ bound) :
    (rows.map cost).sum ≤ rows.length * bound := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have head := fits r (by simp)
    have tail := ih (fun r used => fits r (by simp [used]))
    omega

theorem calls_bound (d n : Nat) (f : CNF Nat) (fs : List (CNF Nat)) (acc : Clause Nat)
    (size : Nat) (positive : 1 ≤ size) (all : ∀ bank ∈ fs,bank.length ≤ size) :
    calls d n (f,fs,acc) ≤ levelBound size n := by
  induction n generalizing fs acc with
  | zero => rfl
  | succ n ih =>
    have wide : (fs.headD [[]]).length ≤ size := by
      cases fs with
      | nil => exact positive
      | cons bank rest => exact all bank (by simp)
    rw [calls,levelBound]
    split
    · omega
    · apply Nat.add_le_add_left
      refine (sum_map_le _ _ _ (fun r _ => ih _ _ (fun bank used => all bank ?_))).trans ?_
      · cases fs with
        | nil => exact (List.not_mem_nil used).elim
        | cons head tail => exact List.mem_cons_of_mem _ used
      · exact Nat.mul_le_mul_right _ wide

theorem calls_at_closed_prefix (d n : Nat) {f : CNF Nat} {r : Clause Nat} (fs : List (CNF Nat))
    (ready : closes d f r = true) : calls d n (f,fs,r) = 1 := by
  cases n <;> simp [calls,ready]

end CanonicalResidual.PairPrefixRefute
