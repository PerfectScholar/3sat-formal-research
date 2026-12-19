import ResidualHornStreamNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Cofactor.HornBlock.Orientation (checks solve_checks)
open PositiveDefects.OrientedHorn (prepare extract)
open RawParity (rawParameter)

set_option maxHeartbeats 2600000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

theorem execute_inO :
    ∃ d, ComputableInO execute P O
      (fun p => (trialCount p+2)*((P p).length+1)^d)
      (fun p => ((P p).length+1)^d) := by
  obtain ⟨dQ,eQ,encodeQuery⟩ := query_poly.exists_degree
  obtain ⟨dSolve,solve⟩ := solvePrepared_inO
  obtain ⟨dFinish,eFinish,finishDegree⟩ := finish_poly.exists_degree
  have h := finishDegree.inO.comp
    ((ComputableInO.id' (encMid := P)).prod (solve.comp encodeQuery.inO))
  let L (p : Plan) := (P p).length
  let M (p : Plan) := ((Q (query p)).length+1)^dSolve
  let A (p : Plan) := (L p+1)^dQ
  let W (p : Plan) := (2*L p+3)^dFinish
  let H (p : Plan) := L p+A p+M p+W p
  have rankL : PolyBounded L L := PolyBounded.self
  have rankM : PolyBounded L M := (query_poly.polyBounded_length.add (.const 1)).pow dSolve
  have rankH : PolyBounded L H :=
    ((rankL.add ((rankL.add (.const 1)).pow dQ)).add rankM).add
      (((PolyBounded.const 2).mul rankL).add (.const 3) |>.pow dFinish)
  obtain ⟨k,d,overhead⟩ := rankH.exists_le
  refine ⟨d,(h.mono (k+1) (fun p => ?_) (fun p => ?_)).of_enc_eq
    (fun p => congrArg O (execute_query p))⟩
  · have size : ((encPair P B) (p,solvePrepared (query p))).length+1 = 2*L p+3 := by
      simp [L]
    dsimp only [Function.comp_apply]
    rw [size]
    change L p+(A p+(trials (query p)+1)*M p)+W p ≤
      (k+1)*((trialCount p+2)*(L p+1)^d+1)
    have aa : L p+A p ≤ (trialCount p+2)*(L p+A p) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have bb := Nat.mul_le_mul_right (M p) (Nat.add_le_add_right (trial_query_le p) 1)
    have cc : W p ≤ (trialCount p+2)*W p := Nat.le_mul_of_pos_left _ (by omega)
    calc
      _ = (L p+A p)+(trials (query p)+1)*M p+W p := by ring
      _ ≤ (trialCount p+2)*(L p+A p)+(trialCount p+2)*M p+(trialCount p+2)*W p :=
        Nat.add_le_add (Nat.add_le_add aa bb) cc
      _ = (trialCount p+2)*H p := by simp [H]; ring
      _ ≤ (trialCount p+2)*(k*(L p+1)^d) := Nat.mul_le_mul_left _ (overhead p)
      _ ≤ _ := by
        rw [Nat.mul_left_comm (trialCount p+2)]
        exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · have size : ((encPair P B) (p,solvePrepared (query p))).length+1 = 2*L p+3 := by
      simp [L]
    dsimp only [Function.comp_apply]
    rw [size]
    change L p+(A p+M p)+W p ≤ (k+1)*((L p+1)^d+1)
    calc
      _ = H p := by simp [H]; ring
      _ ≤ k*(L p+1)^d := overhead p
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

/-- Absorb the prefactor of an ordinary polynomial at base input length plus two. -/
private theorem plusTwo_of_poly {α : Type} {len cost : α → Nat} (poly : PolyBounded len cost) :
    ∃ d, ∀ a,cost a ≤ (len a+2)^d := by
  obtain ⟨k,e,old⟩ := poly.exists_le
  refine ⟨k+e,fun a => ?_⟩
  have constant : k ≤ (len a+2)^k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    cost a ≤ k*(len a+1)^e := old a
    _ ≤ (len a+2)^k*(len a+2)^e :=
      Nat.mul_le_mul constant (Nat.pow_le_pow_left (by omega) _)
    _ = _ := (pow_add _ _ _).symm

private theorem eqBudget (f : CNF Nat) :
    trialCount (planRaw f) ≤ (radix (labels (query (planRaw f)))) ^ chosenRows f := by
  cases h : planRaw f with
  | none => simp [h,trialCount,chosenRows]
  | some tag => cases tag <;> simp [h,trialCount,chosenRows,query,trials]

/-- A single deterministic machine uses an exponent linear in the row count
of the board it searches, with polynomial charged workspace. -/
theorem run_inO :
    ∃ D, ComputableInO run encCNF O
      (fun f => ((encCNF f).length+2)^(D*(chosenRows f+1)))
      (fun f => ((encCNF f).length+2)^D) := by
  obtain ⟨dP,eP,planDegree⟩ := planRaw_poly.exists_degree
  obtain ⟨d,done⟩ := execute_inO
  have scheduled := done.comp planDegree.inO
  let X (f : CNF Nat) := (encCNF f).length+2
  let Y (f : CNF Nat) := ((P (planRaw f)).length+1)^d
  have prepPoly : PolyBounded (fun f => (encCNF f).length) Y :=
    (planRaw_poly.polyBounded_length.add (.const 1)).pow d
  obtain ⟨b,boundY⟩ := plusTwo_of_poly prepPoly
  have radixBound := ((radix_poly.comp labels_poly).comp query_poly).comp planRaw_poly
  obtain ⟨e,boundRadix⟩ := plusTwo_of_poly radixBound.polyBounded
  have runs (f : CNF Nat) : trialCount (planRaw f) ≤ X f ^ (e*chosenRows f) := by
    calc
      _ ≤ (radix (labels (query (planRaw f)))) ^ chosenRows f := eqBudget f
      _ ≤ (X f ^ e) ^ chosenRows f := Nat.pow_le_pow_left (boundRadix f) _
      _ = _ := (pow_mul _ _ _).symm
  let D := dP+b+e
  refine ⟨D,(scheduled.mono 4 (fun f => ?_) (fun f => ?_)).of_enc_eq (fun _ => rfl)⟩
  · let r := chosenRows f
    let Z := X f ^ (e*r)
    have hp : 1 ≤ X f := by dsimp [X]; omega
    have hZ : 1 ≤ Z := Nat.one_le_pow _ _ hp
    have count : trialCount (planRaw f)+2 ≤ 3*Z := by
      have found : trialCount (planRaw f) ≤ Z := runs f
      omega
    have preparation : ((encCNF f).length+1)^dP ≤ X f ^ dP :=
      Nat.pow_le_pow_left (by dsimp [X]; omega) _
    have exponent : e*r+b ≤ D*(r+1) := by
      dsimp [D]
      nlinarith
    have prepExponent : dP ≤ D*(r+1) := by
      dsimp [D]
      nlinarith
    have main : (trialCount (planRaw f)+2)*Y f ≤ 3*(X f)^(D*(r+1)) := by
      calc
        _ ≤ (3*Z)*(X f^b) := Nat.mul_le_mul count (boundY f)
        _ = 3*((X f)^(e*r+b)) := by rw [pow_add,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp exponent)
    change ((encCNF f).length+1)^dP+(trialCount (planRaw f)+2)*Y f ≤ 4*((X f)^(D*(r+1))+1)
    have small := preparation.trans (Nat.pow_le_pow_right hp prepExponent)
    omega
  · have hp : 1 ≤ X f := by dsimp [X]; omega
    have ha : ((encCNF f).length+1)^dP ≤ X f ^ D :=
      (Nat.pow_le_pow_left (by dsimp [X]; omega) _).trans (Nat.pow_le_pow_right hp (by dsimp [D]; omega))
    have hb : Y f ≤ X f ^ D :=
      (boundY f).trans (Nat.pow_le_pow_right hp (by dsimp [D]; omega))
    change ((encCNF f).length+1)^dP+Y f ≤ 4*(X f ^ D+1)
    omega

theorem horn_promise_total {f : CNF Nat} (horn : (extract f).2.IsHorn) :
    (run f).isSome = true ∧ chosenRows f ≤ rawParameter f := by
  let q := extract f
  have yes : TwoSAT.solve (checks (prepare q).2) = true := by
    apply (solve_checks _).mpr
    refine ⟨fun _ => false,fun c hc => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have noFlip : PolarityChange.lit (fun _ => false) = id := by
      funext l
      cases l
      rfl
    simpa [PolarityChange.row,noFlip] using horn r hr
  by_cases live : XORSAT.solve q.1 = true
  · have live' : XORSAT.solve (extract f).1 = true := live
    have yes' : TwoSAT.solve (checks (prepare (extract f)).2) = true := yes
    simp [run,planRaw,planMixed,readyPlan,execute,chosenRows,rowCount,paint,rawParameter,
      CliqueRows.projectedRows,live',yes']
  · have live' : XORSAT.solve (extract f).1 ≠ true := live
    simp [run,planRaw,planMixed,execute,chosenRows,live']

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream
