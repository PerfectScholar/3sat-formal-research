import ResidualChoiceAffinePairPackedOracle

namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.Certificate

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport

def value (support : List Nat) (i : Nat) : Bool := support.contains i

def differs (samples : List (List Nat)) (u v : Nat) : Bool :=
  samples.any (fun a => value a u ^^ value a v)

def agrees (samples : List (List Nat)) (u v : Nat) : Bool :=
  samples.any (fun a => !(value a u ^^ value a v))

def separates (f : CNF Nat) (samples : List (List Nat)) : Bool :=
  let vars := CommonQuotient.active (BinaryQuotient.background f)
  samples.all (fun a => (SignedSaturation.smallRows f).eval (value a)) &&
    vars.all (fun u => vars.all (fun v => (u == v) || (differs samples u v && agrees samples u v)))

theorem separates_edges {f : CNF Nat} {samples : List (List Nat)}
    (checked : separates f samples = true) : BinaryQuotient.edges f = [] := by
  let p := BinaryQuotient.background f
  let names := CommonQuotient.active p
  have good : (samples.all (fun a => (SignedSaturation.smallRows f).eval (value a)) = true) ∧
      (names.all (fun u => names.all (fun v => (u == v) || (differs samples u v && agrees samples u v)))) = true :=
    (Bool.and_eq_true _ _).mp checked
  have width : Implicate.Binary p := by
    have widths : ∀ r ∈ SignedSaturation.smallRows f, r.length ≤ 2 :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
    exact ⟨widths,widths⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e listed
  obtain ⟨plan,distinct⟩ := List.mem_filter.mp listed
  obtain ⟨u,live,rfl⟩ := List.mem_map.mp plan
  let v := (CommonQuotient.choose p u).1
  let bit := (CommonQuotient.choose p u).2
  have rest := CommonQuotient.choose_valid width live
  have ne : (u == v) = false := Bool.eq_false_iff.mpr (fun eq =>
    (bne_iff_ne.mp distinct : u ≠ v) (beq_iff_eq.mp eq))
  have pair := List.all_eq_true.mp (List.all_eq_true.mp good.2 u live) v rest.1
  have both : differs samples u v = true ∧ agrees samples u v = true := by
    simpa only [ne,Bool.false_or,Bool.and_eq_true] using pair
  have chosen : ∀ a ∈ samples, (value a u ^^ value a v) = bit := by
    intro a ha
    have sat : (SignedSaturation.smallRows f).eval (value a) = true :=
      List.all_eq_true.mp good.1 a ha
    have same := (CommonQuotient.key_exact width u v bit).mp rest.2 (value a) (Or.inl sat)
    rw [same]
    cases value a v <;> cases bit <;> rfl
  cases eq : bit
  · obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp both.1
    exact Bool.false_ne_true ((eq.symm.trans (chosen a ha).symm).trans yes)
  · obtain ⟨a,ha,no⟩ := List.any_eq_true.mp both.2
    have fixed := (chosen a ha).trans eq
    simp [fixed] at no

theorem unary_stationary {f : CNF Nat} (root : Packed.refutes f = false)
    (singles : Packed.findFailed f = none) : AffinePhaseClosure.close f = f := by
  have fixed : AffinePhaseClosure.step f = f := by
    simp [AffinePhaseClosure.step,← Packed.refutes_exact,← Packed.findFailed_exact,root,singles]
  rw [AffinePhaseClosure.close_iterate,Function.iterate_fixed fixed]

theorem old_misses {f old : CNF Nat} (root : Packed.refutes f = false)
    (singles : Packed.findFailed f = none)
    (live : AffinePairClosure.binaryReject (f ++ Packed.learned f) = false)
    (same : BinaryQuotient.prepare (f ++ Packed.learned f) = old)
    (oldRoot : Packed.refutes old = false) (oldSingles : Packed.findFailed old = none) :
    AffinePairClosure.reject f = false := by
  unfold AffinePairClosure.reject
  rw [unary_stationary root singles]
  simp only [← Packed.refutes_exact f,root,Bool.false_eq_true,ite_false,
    AffinePairClosure.finish,AffinePairClosure.strengthen,← Packed.learned_exact f,live,same,
    AffinePhaseClosure.reject,unary_stationary oldRoot oldSingles,← Packed.refutes_exact old,oldRoot]

theorem append_step {f facts : CNF Nat} (next : Packed.learned f = facts)
    (rank : (BinaryQuotient.prepare (f ++ facts.dedup.filter (fun r => !(f.contains r)))).numVars ≥
      (f ++ facts.dedup.filter (fun r => !(f.contains r)) : CNF Nat).numVars)
    (singles : Packed.findFailed f = none) (run : halted f = false) :
    advance f = f ++ facts.dedup.filter (fun r => !(f.contains r)) := by
  have scored : AffinePairClosure.learned f = facts := (Packed.learned_exact f).symm.trans next
  simp only [advance,run,Bool.false_eq_true,ite_false,← Packed.findFailed_exact,singles,pairRound,
    appendFresh,fresh,scored,Nat.not_lt_of_ge rank]
  split <;> rfl

theorem pin_step {f : CNF Nat} {l : Literal Nat} (found : Packed.findFailed f = some l)
    (run : halted f = false) : advance f = fixLiteral f l := by
  simp [advance,run,← Packed.findFailed_exact,found]

def Reaches (n : Nat) (f : CNF Nat) : Prop :=
  ∃ j ≤ n, halted (advance^[j] f) = true

theorem reaches_here {f : CNF Nat} (done : halted f = true) : Reaches 0 f :=
  ⟨0,le_rfl,done⟩

theorem reaches_from {n : Nat} {f g : CNF Nat}
    (ifLive : halted f = false → advance f = g) (seen : Reaches n g) : Reaches (n + 1) f := by
  cases stop : halted f
  · obtain ⟨j,hj,done⟩ := seen
    exact ⟨j+1,Nat.add_le_add_right hj 1,by rw [Function.iterate_succ_apply,ifLive stop]; exact done⟩
  · exact ⟨0,Nat.zero_le _,stop⟩

theorem rejects_of_reaches {n : Nat} {f : CNF Nat} (enough : n ≤ SignedLearning.fuel f)
    (seen : Reaches n f.dedup) : reject f = true := by
  obtain ⟨j,hj,stop⟩ := seen
  have within := hj.trans enough
  have stable : advance (advance^[j] f.dedup) = advance^[j] f.dedup := by simp [advance,stop]
  unfold reject
  rw [close_iterate]
  generalize SignedLearning.fuel f = fuel at within ⊢
  calc
    halted (advance^[fuel] f.dedup) =
        halted (advance^[fuel-j+j] f.dedup) :=
      congrArg (fun n => halted (advance^[n] f.dedup)) (Nat.sub_add_cancel within).symm
    _ = halted (advance^[fuel-j] (advance^[j] f.dedup)) :=
      congrArg halted (Function.iterate_add_apply advance _ _ _)
    _ = true := (congrArg halted (Function.iterate_fixed stable _)).trans stop

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.Certificate
