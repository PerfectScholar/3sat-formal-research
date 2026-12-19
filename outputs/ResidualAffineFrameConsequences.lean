import ResidualAffineBinaryAbsorptionNative
import ResidualScopeGuardImplicationTableNative

/-! Collect the short affine consequences of a binary frame using one implication table. -/
namespace CanonicalResidual.AffineFrameConsequences

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PinSummary.ExteriorScope

abbrev Oracle := GuardImplicationTable.Oracle
abbrev Eqn := AffineEquation Nat

def entailsRow (o : Oracle) (r : Clause Nat) : Bool :=
  if r.isEmpty then o.1 else
    let first := r.headD (0,false)
    let last := if r.tail.isEmpty then first else r.tail.headD (0,false)
    GuardImplicationTable.precedes o (first.1,!first.2) last

private theorem dead_exact {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 2) :
    (GuardImplicationTable.build f).1 = true ↔ ¬ f.Satisfiable :=
  GuardImplicationTable.conflict_exact small

theorem entailsRow_exact {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 2)
    {c : Clause Nat} (short : c.length ≤ 2) :
    entailsRow (GuardImplicationTable.build f) c = true ↔ ∀ a, f.eval a = true → c.eval a = true := by
  rcases c with _ | ⟨⟨v,p⟩,_ | ⟨⟨w,q⟩,rest⟩⟩
  · simp [entailsRow,dead_exact small,CNF.Satisfiable,Clause.eval]
  · rw [show entailsRow (GuardImplicationTable.build f) [(v,p)] =
      GuardImplicationTable.precedes (GuardImplicationTable.build f) (v,!p) (v,p) from rfl,
      GuardImplicationTable.precedes_exact small]
    simp only [GuardAnchorOrder.Precedes]
    apply forall_congr' fun a => imp_congr_right fun _ => ?_
    cases p <;> cases h : a v <;> simp [Clause.eval_cons,Literal.eval,h]
  · have empty : rest = [] := by simpa using short
    subst rest
    rw [show entailsRow (GuardImplicationTable.build f) [(v,p),(w,q)] =
      GuardImplicationTable.precedes (GuardImplicationTable.build f) (v,!p) (w,q) from rfl,
      GuardImplicationTable.precedes_exact small]
    simp only [GuardAnchorOrder.Precedes]
    apply forall_congr' fun a => imp_congr_right fun _ => ?_
    cases p <;> cases q <;> cases h : a v <;> cases k : a w <;>
      simp [Clause.eval_cons,Literal.eval,h,k]

def entailsEquation (o : Oracle) (e : Eqn) : Bool :=
  (AffineWidthTwo.asCNF [e]).all (entailsRow o)

theorem entailsEquation_exact {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 2)
    {e : Eqn} (short : e.vars.length ≤ 2) :
    entailsEquation (GuardImplicationTable.build f) e = true ↔ ∀ a, f.eval a = true → e.Holds a := by
  have narrow : AffineWidthTwo.Narrow [e] := fun d hd => (List.mem_singleton.mp hd).symm ▸ short
  have links (a : Nat → Bool) : (AffineWidthTwo.asCNF [e]).eval a = true ↔ e.Holds a := by
    rw [AffineWidthTwo.asCNF_exact narrow]
    simp [AffineSystem.Holds]
  simp only [entailsEquation,List.all_eq_true]
  constructor
  · intro h a model
    apply (links a).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (entailsRow_exact small (AffineWidthTwo.asCNF_width _ c hc)).mp (h c hc) a model
  · intro h c hc
    exact (entailsRow_exact small (AffineWidthTwo.asCNF_width _ c hc)).mpr fun a model =>
      (CNF.eval_eq_true_iff ..).mp ((links a).mpr (h a model)) c hc

def catalog (f : CNF Nat) : XORSAT.System :=
  (AffineWidthTwo.supports f.distinctVars).flatMap AffineWidthTwo.alternatives

theorem catalog_iff (f : CNF Nat) (e : Eqn) :
    e ∈ catalog f ↔ e.vars.length ≤ 2 ∧ e.vars ⊆ f.vars := by
  rcases e with ⟨vs,b⟩
  rcases vs with _ | ⟨v,_ | ⟨w,_ | ⟨u,rest⟩⟩⟩ <;> cases b <;>
    simp [catalog,AffineWidthTwo.supports,AffineWidthTwo.alternatives,List.mem_flatMap,CNF.mem_distinctVars]

def collect (p : Oracle × XORSAT.System) : XORSAT.System :=
  p.2.filter (entailsEquation p.1)

def hull (f : CNF Nat) : XORSAT.System := collect (GuardImplicationTable.build f,catalog f)

theorem hull_iff {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 2) (e : Eqn) :
    e ∈ hull f ↔ e.vars.length ≤ 2 ∧ e.vars ⊆ f.vars ∧ ∀ a, f.eval a = true → e.Holds a := by
  simp only [hull,collect,List.mem_filter,catalog_iff]
  exact ⟨fun ⟨⟨w,s⟩,h⟩ => ⟨w,s,(entailsEquation_exact small w).mp h⟩,
    fun ⟨w,s,h⟩ => ⟨⟨w,s⟩,(entailsEquation_exact small w).mpr h⟩⟩

theorem hull_narrow (f : CNF Nat) : AffineWidthTwo.Narrow (hull f) :=
  fun e h => ((catalog_iff f e).mp (List.mem_filter.mp h).1).1

theorem hull_scope (f : CNF Nat) {e : Eqn} (used : e ∈ hull f) : e.vars ⊆ f.vars :=
  ((catalog_iff f e).mp (List.mem_filter.mp used).1).2

theorem hull_holds {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 2) {a : Nat → Bool}
    (model : f.eval a = true) : (hull f).Holds a :=
  fun e h => ((hull_iff small e).mp h).2.2 a model

private abbrev O := GuardImplicationTable.encOracle
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev N := AffineRows.encNames

set_option maxHeartbeats 1200000 in
private theorem entailsRow_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => entailsRow p.1 p.2)
    (encPair O R) encBool := by
  let rows := snd O R
  let first := (headD (encA := L) (encL := R) (0,false)).comp rows
  have flip : ComputableInPolyTime (fun l : Literal Nat => (l.1,!l.2)) L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  let rest := (ComputableInPolyTime.tail (encA := L) (encL := R)).comp rows
  let empty : ComputableInPolyTime List.isEmpty R encBool := listIsEmpty (encA := L)
  let last := (empty.comp rest).ite first ((headD (encA := L) (encL := R) (0,false)).comp rest)
  let query := GuardImplicationTable.precedes_poly.comp ((fst O R).prod ((flip.comp first).prod last))
  exact (empty.comp rows).ite (fst O R).fst' query

set_option maxHeartbeats 1200000 in
private theorem entailsEquation_poly :
    ComputableInPolyTime (fun p : Oracle × Eqn => entailsEquation p.1 p.2) (encPair O E) encBool := by
  let I := encPair O E
  let linked := Cofactor.AffineHorn.asCNF_poly.comp (cons' (snd O E) (const []))
  have move : ComputableInPolyTime (fun p : (Oracle × Eqn) × Clause Nat => (p.1.1,p.2))
      (encPair I R) (encPair O R) := (fst I R).fst'.prod (snd I R)
  exact allWithInput (test := fun (p : Oracle × Eqn) r => entailsRow p.1 r) linked (entailsRow_poly.comp move)

theorem catalog_poly : ComputableInPolyTime catalog encCNF G := by
  have source := (CNF.computableInPolyTime_distinctVars encNat : ComputableInPolyTime CNF.distinctVars encCNF N)
  exact flatMapWithInput (f := fun (_ : CNF Nat) vs => AffineWidthTwo.alternatives vs)
    (AffineWidthTwo.supports_poly.comp source) (AffineWidthTwo.alternatives_poly.comp (snd encCNF N))
set_option maxHeartbeats 1200000 in
theorem hull_poly : ComputableInPolyTime hull encCNF G := by
  let I := encPair O G
  have move : ComputableInPolyTime (fun p : (Oracle × XORSAT.System) × Eqn => (p.1.1,p.2))
      (encPair I E) (encPair O E) := (fst I E).fst'.prod (snd I E)
  have scan : ComputableInPolyTime collect I G :=
    filterWithInput (test := fun (p : Oracle × XORSAT.System) e => entailsEquation p.1 e)
      (snd O G) (entailsEquation_poly.comp move)
  exact scan.comp (GuardImplicationTable.build_poly.prod catalog_poly)

end CanonicalResidual.AffineFrameConsequences
