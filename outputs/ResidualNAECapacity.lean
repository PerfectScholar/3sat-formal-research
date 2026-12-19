import ResidualNAEAugmentedBatch

/-! The polynomial-size clause pool cannot make the ternary batch affordable. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

private theorem cap_growth (m : Nat) (large : 16 ≤ m) :
    (12*m+2)^6 < (9 : Nat)^m := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+16 := ⟨m-16,by omega⟩
  clear large
  induction n with
  | zero => decide
  | succ n ih =>
    let old := 12*(n+16)+2
    let fresh := 12*(n+1+16)+2
    have ratio : 3*fresh ≤ 4*old := by dsimp [old,fresh]; omega
    have raised := Nat.pow_le_pow_left ratio 6
    rw [Nat.mul_pow,Nat.mul_pow] at raised
    have dominated : fresh^6 ≤ 9*old^6 := by
      norm_num at raised
      omega
    calc
      fresh^6 ≤ 9*old^6 := dominated
      _ < 9*9^(n+16) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 9^(n+1+16) := by
        calc
          _ = 9^((n+16)+1) := (Nat.mul_comm _ _).trans (pow_succ (9 : Nat) (n+16)).symm
          _ = _ := congrArg (fun e : Nat => (9 : Nat)^e) (by omega)

theorem closed_length_plus_one {edges : Hypergraph} (size : ThreeUniform edges) :
    (ConsequenceClosure.closedFormula (encode edges)).length + 1 ≤ (12*edges.card+2)^3 := by
  let f := encode edges
  let p := ConsequenceClosure.prepare f
  let n := (ConsequenceClosure.signedNames f.distinctVars).length
  have occurrences := CNF.length_vars_le_mul_length (φ := f)
    (fun r hr => (shape_encode size r hr).1.le)
  have live : f.distinctVars.length ≤ 6 * edges.card := by
    rw [CNF.length_distinctVars]
    have raw : f.length = 2 * edges.card := encode_length edges
    rw [raw] at occurrences
    exact f.numVars_le_length_vars.trans (by omega)
  have lengthNames : n = 2 * f.distinctVars.length := by
    simp [n,ConsequenceClosure.signedNames,List.length_flatMap,Nat.mul_comm]
  have alphabet : n ≤ 12*edges.card := by rw [lengthNames]; omega
  have count : p.2.1.length = 1+n+n^2+n^3 := by
    change (ConsequenceClosure.shortWords (ConsequenceClosure.signedNames f.distinctVars) 3).length = _
    rw [show (3 : Nat) = 2+1 from rfl,ConsequenceClosure.length_shortWords_succ,
      show (2 : Nat) = 1+1 from rfl,ConsequenceClosure.length_shortWords_succ,
      show (1 : Nat) = 0+1 from rfl,ConsequenceClosure.length_shortWords_succ]
    change 1+n*(1+n*(1+n*1)) = _
    ring
  have learned := (ConsequenceClosure.atRound_sublist p p.2.1.length).length_le
  change (ConsequenceClosure.close p).length ≤ p.2.1.length at learned
  rw [count] at learned
  change (f ++ ConsequenceClosure.close p).length + 1 ≤ _
  rw [List.length_append,show f.length = 2*edges.card from encode_length edges]
  calc
    _ ≤ 2*edges.card+(1+n+n^2+n^3)+1 := by omega
    _ ≤ 2*edges.card+(1+12*edges.card+(12*edges.card)^2+(12*edges.card)^3)+1 := by gcongr
    _ ≤ _ := by
      have identity : (12*edges.card+2)^3 =
          2*edges.card+(1+12*edges.card+(12*edges.card)^2+(12*edges.card)^3)+1 +
            (5*(12*edges.card)^2+130*edges.card+6) := by ring
      rw [identity]
      omega

theorem fallback_preparation_capacity {edges : Hypergraph} (size : ThreeUniform edges)
    (large : 16 ≤ edges.card) :
    ((AutarkyProfile.prepare (TwoLayerRecovery.step
      (ConsequenceClosure.closedFormula (encode edges))).dedup).length+1)^2 <
      3^(encode edges).length := by
  let closed := ConsequenceClosure.closedFormula (encode edges)
  let trimmed := (TwoLayerRecovery.step closed).dedup
  have inClosed : (AutarkyProfile.prepare trimmed).Sublist closed :=
    (AutarkyProfile.prepare_sublist trimmed).trans
      ((List.dedup_sublist (TwoLayerRecovery.step closed)).trans (TwoLayerRecovery.step_sublist closed))
  have bound := Nat.add_le_add_right inClosed.length_le 1
  have power := Nat.pow_le_pow_left (bound.trans (closed_length_plus_one size)) 2
  have cap := cap_growth edges.card large
  calc
    _ ≤ ((12*edges.card+2)^3)^2 := power
    _ = (12*edges.card+2)^6 := (pow_mul (12*edges.card+2) 3 2).symm
    _ < (9 : Nat)^edges.card := cap
    _ = _ := by rw [encode_length,pow_mul]; rfl

theorem more_than_threshold_of_noncolorable {edges : Hypergraph} (size : ThreeUniform edges)
    {limit : Nat} (expand : LargeUnions edges limit) (bad : ¬ ∃ a, Coloring edges a) :
    limit < edges.card := by
  by_contra bound
  have lower : LargeUnions edges edges.card := fun t sub live count =>
    expand t sub live (count.trans (Nat.le_of_not_gt bound))
  have compatible : ∀ e ∈ edges, e ⊆ (∅ : Finset Nat) → Mixed e (fun _ => false) := by
    intro e he h
    have impossible := Finset.card_le_card h
    simp [size e he] at impossible
  obtain ⟨a,_,model⟩ := extend_coloring edges ∅ (fun _ => false) size lower compatible (.inl (by simp))
  exact bad ⟨a,model⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.fallback_preparation_capacity
