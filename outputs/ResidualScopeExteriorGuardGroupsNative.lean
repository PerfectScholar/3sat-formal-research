import ResidualScopeExteriorGuardGroups
import ResidualScopeExteriorConflictNative

/-! Charge grouping, the guard tests and the downstream check on the reduced formula. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardGroups

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encPair C K
private abbrev QR := encPair Q R
private abbrev QC := encPair Q C
private abbrev O := encOption B

private theorem inner_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => inner p.1 p.2)
    (encPair K R) R := by
  exact filterWithInput (snd K R) (contains (fst (encPair K R) L).fst' (snd (encPair K R) L).fst')

private theorem outer_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => outer p.1 p.2)
    (encPair K R) R :=
  filterWithInput (snd K R) (bool_not.comp (contains (fst (encPair K R) L).fst' (snd (encPair K R) L).fst'))

theorem keys_poly : ComputableInPolyTime keys Q C :=
  (AutarkyProfile.dedup_poly R).comp ConflictComponents.potential_poly

theorem group_poly : ComputableInPolyTime (fun p : Query × Clause Nat => group p.1 p.2) QR C := by
  let context := fst QR R
  let projected := inner_poly.comp (context.fst'.snd'.prod (snd QR R))
  exact filterWithInput (test := fun (p : Query × Clause Nat) (r : Clause Nat) => inner p.1.2 r == p.2)
    (fst Q R).fst' (beq projected context.snd')

theorem guards_poly : ComputableInPolyTime (fun p : Query × Clause Nat => guards p.1 p.2) QR C := by
  let scope := (fst Q R).snd'
  let record := encPair K C
  have emit : ComputableInPolyTime (fun p : List Nat × CNF Nat => p.2.map (outer p.1)) record C :=
    mapWithInput (f := fun (p : List Nat × CNF Nat) (r : Clause Nat) => outer p.1 r)
      (snd K C) (outer_poly.comp ((fst record R).fst'.prod (snd record R)))
  exact (emit.comp (scope.prod group_poly)).of_enc_eq (fun _ => rfl)

theorem guardNarrow_poly : ComputableInPolyTime guardNarrow C B :=
  allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2))
    (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 2))

set_option maxHeartbeats 650000 in
theorem forced_poly : ComputableInPolyTime (fun p : Query × Clause Nat => forced p.1 p.2) QR B :=
  (bool_and' guardNarrow_poly (bool_not.comp TwoSAT.computableInPolyTime_solve)).comp guards_poly

set_option maxHeartbeats 650000 in
theorem promoted_poly : ComputableInPolyTime promoted Q C :=
  filterWithInput (test := fun (q : Query) (k : Clause Nat) => forced q k) keys_poly forced_poly

private theorem untouched_poly : ComputableInPolyTime (fun p : Query × CNF Nat => untouched p.1 p.2) QC C := by
  let ctx := fst QC R
  let key := inner_poly.comp (ctx.fst'.snd'.prod (snd QC R))
  exact filterWithInput (test := fun (p : Query × CNF Nat) (r : Clause Nat) => !p.2.contains (inner p.1.2 r))
    (fst Q C).fst' (bool_not.comp (contains ctx.snd' key))

attribute [local irreducible] promoted reduce ConflictComponents.check

set_option maxHeartbeats 650000 in
theorem reduce_poly : ComputableInPolyTime reduce Q C := by
  have stored : ComputableInPolyTime (fun q : Query => (q,promoted q)) Q QC := id'.prod promoted_poly
  have merged := listAppend' (snd Q C) untouched_poly
  exact (merged.comp stored).of_enc_eq (fun q => by simp only [reduce,Function.comp_apply]; rfl)

def run (cap : Nat) (q : Query) : Option Bool := ConflictComponents.check cap (reduce q,q.2)

theorem run_exact {cap : Nat} {q : Query} {answer : Bool} (yes : run cap q = some answer) :
    answer = true ↔ Universal q.1 q.2 :=
  (ConflictComponents.check_exact yes).trans (universal_reduce q)

theorem run_ready {cap : Nat} {q : Query} (narrow : Polarity.binaryInside q.1 q.2 = true)
    (fits : ∀ g ∈ ConflictComponents.parts (reduce q,q.2), 2^(Polarity.bipolar g q.2).length ≤ cap) :
    (run cap q).isSome = true :=
  ConflictComponents.check_ready ((binaryInside_reduce q).mpr narrow) fits

set_option maxHeartbeats 650000 in
theorem run_poly : ComputableInPolyTime (fun p : Nat × Query => run p.1 p.2) (encPair U Q) O := by
  have rewritten : ComputableInPolyTime (fun q : Query => (reduce q,q.2)) Q Q :=
    reduce_poly.prod (snd C K)
  have input : ComputableInPolyTime (fun p : Nat × Query => (p.1,(reduce p.2,p.2.2)))
      (encPair U Q) (encPair U Q) := (fst U Q).prod (rewritten.comp (snd U Q))
  exact (ConflictComponents.check_poly.comp input).of_enc_eq (fun _ => rfl)

theorem run_fixed_poly (k : Nat) : ComputableInPolyTime (run (2^k)) Q O :=
  (run_poly.comp ((const (encOut := U) (2^k)).prod (id' (encIn := Q)))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PinSummary.ExteriorScope.GuardGroups
