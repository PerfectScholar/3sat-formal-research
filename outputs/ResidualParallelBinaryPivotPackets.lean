import ResidualBinaryPivotClosurePackets

namespace CanonicalResidual.PinSummary.ExteriorScope.ParallelBinaryPivotPackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block Query accepts)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (inside)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffinePairPackets (Models)
open BinaryExactClosurePackets (entails entails_exact)
open BinaryPivotClosurePackets (collect collect_width collect_sound)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF boundary_exact boundary_width)

set_option maxHeartbeats 350000
set_option maxRecDepth 20000

abbrev SplitRow := GuardComponents.Row

def live (g : CNF Nat) (b : Block) : Block :=
  b.filter (fun r => !entails g r.1)

def unitOnly (b : Block) : Bool := b.all fun r => r.2.length == 1

def key (r : SplitRow) : Literal Nat := r.2.headD (0,false)

def opposed (x y : Literal Nat) : Bool := (x.1 == y.1) && !(x.2 == y.2)

theorem opposed_exact (x y : Literal Nat) : opposed x y = true ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  simp [opposed,Bool.and_eq_true]

def pairPass (g : CNF Nat) (r s : SplitRow) : Bool :=
  if opposed (key r) (key s) then entails g (r.1 ++ s.1) else true

def jointly (g : CNF Nat) (b : Block) : Bool :=
  b.all fun r => b.all fun s => pairPass g r s

def verifies (g : CNF Nat) (b : Block) : Bool :=
  let t := live g b
  unitOnly t && jointly g t

private theorem singleton {b : Block} (units : unitOnly b = true) {r : SplitRow} (used : r ∈ b) :
    r.2 = [key r] := by
  have count : r.2.length = 1 := beq_iff_eq.mp (List.all_eq_true.mp units r used)
  obtain ⟨l,row⟩ := List.length_eq_one_iff.mp count
  simp [key,row]

private theorem inner_or (r s : SplitRow) (x : Assignment) :
    (r.1 ++ s.1).eval x = true ↔ r.1.eval x = true ∨ s.1.eval x = true := by
  simp only [Clause.eval,List.any_append,Bool.or_eq_true]

private theorem unit_clause (r : SplitRow) (a : Assignment) (single : r.2 = [key r]) :
    r.2.eval a = true ↔ a (key r).1 = (key r).2 := by
  simp only [single,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff]

theorem jointly_exact {g : CNF Nat} {b : Block}
    (thin : ∀ r ∈ g,r.length ≤ 2) (units : unitOnly b = true) :
    jointly g b = true ↔ ∀ x : Assignment,g.eval x = true → ∃ a,accepts b x a := by
  constructor
  · intro checked x base
    have pair (r s : SplitRow) (hr : r ∈ b) (hs : s ∈ b) (op : opposed (key r) (key s) = true) :
        r.1.eval x = true ∨ s.1.eval x = true := by
      have test : pairPass g r s = true := List.all_eq_true.mp (List.all_eq_true.mp checked r hr) s hs
      have implied : entails g (r.1 ++ s.1) = true := by simpa only [pairPass,op,ite_true] using test
      exact (inner_or r s x).mp ((entails_exact thin _).mp implied x base)
    let a : Assignment := fun v => b.any fun r => !(r.1.eval x) && (key r == (v,true))
    refine ⟨a,fun r hr => ?_⟩
    by_cases on : r.1.eval x = true
    · exact Or.inl on
    · apply Or.inr
      apply (unit_clause r a (singleton units hr)).mpr
      have off := Bool.eq_false_of_not_eq_true on
      cases phase : (key r).2 with
      | true =>
        apply List.any_eq_true.mpr
        exact ⟨r,hr,by simp [off,Prod.ext_iff,phase]⟩
      | false =>
        apply Bool.eq_false_of_not_eq_true
        intro yes
        obtain ⟨s,hs,causes⟩ := List.any_eq_true.mp yes
        have hs0 : s.1.eval x = false := by simpa using (Bool.and_eq_true_iff.mp causes).1
        have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp causes).2
        have clash : opposed (key r) (key s) = true := by
          apply (opposed_exact ..).mpr
          rw [same]
          exact ⟨rfl,by simp [phase]⟩
        rcases pair r s hr hs clash with yes | yes
        · exact on yes
        · exact Bool.noConfusion (hs0.symm.trans yes)
  · intro lift
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hs
    by_cases op : opposed (key r) (key s) = true
    · simp only [pairPass,op,ite_true]
      apply (entails_exact thin _).mpr
      intro x base
      obtain ⟨a,model⟩ := lift x base
      apply (inner_or r s x).mpr
      by_cases left : r.1.eval x = true
      · exact Or.inl left
      · refine Or.inr ?_
        by_contra right
        have br := (unit_clause r a (singleton units hr)).mp ((model r hr).resolve_left left)
        have bs := (unit_clause s a (singleton units hs)).mp ((model s hs).resolve_left right)
        obtain ⟨same,apart⟩ := (opposed_exact ..).mp op
        rw [same] at br
        exact apart (br.symm.trans bs)
    · simp [pairPass,op]

theorem live_exact {g : CNF Nat} {b : Block} (thin : ∀ r ∈ g,r.length ≤ 2)
    {x : Assignment} (on : g.eval x = true) (a : Assignment) :
    accepts (live g b) x a ↔ accepts b x a := by
  constructor
  · intro trimmed r used
    by_cases test : entails g r.1 = true
    · exact Or.inl ((entails_exact thin _).mp test x on)
    · exact trimmed r (List.mem_filter.mpr ⟨used,by simpa using test⟩)
  · exact fun original r used => original r (List.mem_filter.mp used).1

theorem verifies_exact {g : CNF Nat} {b : Block}
    (thin : ∀ r ∈ g,r.length ≤ 2) (units : unitOnly (live g b) = true) :
    verifies g b = true ↔ ∀ x : Assignment,g.eval x = true → ∃ a,accepts b x a := by
  simp only [verifies,units,Bool.true_and,jointly_exact thin units]
  exact forall_congr' fun _ => imp_congr_right fun on => exists_congr fun a => live_exact thin on a

def summary (b : Block) : CNF Nat :=
  boundaryCNF (collect (raw b)) (inside b)

theorem summary_width (b : Block) : ∀ r ∈ summary b,r.length ≤ 2 :=
  boundary_width _ _

def certify (b : Block) : Option (CNF Nat) :=
  let g := summary b
  if verifies g b then some g else none

theorem certify_of_lift {b : Block} (units : unitOnly (live (summary b) b) = true)
    (law : ∀ x : Assignment,(summary b).eval x = true → ∃ a,accepts b x a) :
    (certify b).isSome = true := by
  have tested := (verifies_exact (summary_width b) units).mpr law
  unfold certify
  dsimp only
  rw [ite_eq_left tested]
  rfl

theorem certify_exact {b : Block} {g : CNF Nat} (hit : certify b = some g) :
    (∀ r ∈ g,r.length ≤ 2) ∧
    (∀ x : Assignment,g.eval x = true → ∃ a,accepts b x a) ∧
    (∀ a : Assignment,(raw b).eval a = true → g.eval a = true) := by
  simp only [certify] at hit
  split at hit
  · rename_i passes
    obtain rfl := (Option.some.inj hit).symm
    have units : unitOnly (live (summary b) b) = true := (Bool.and_eq_true_iff.mp passes).1
    refine ⟨summary_width b,(verifies_exact (summary_width b) units).mp passes,?_⟩
    intro a model
    apply (boundary_exact (collect_width _) _ _).mpr
    exact ⟨_,collect_sound model,fun _ _ => rfl⟩
  · contradiction

def report (b : Block) : Option State :=
  ((certify b).map (fun g => (([],g) : State))).orElse (fun _ => BinaryPivotClosurePackets.report b)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,accepts b x a) ∧
    (∀ x a,accepts b x a → Models out (blend q.2 x a)) := by
  cases h : certify b with
  | none => exact BinaryPivotClosurePackets.report_exact used (by simpa [report,h] using hit)
  | some g =>
    have shape : ([],g) = out := by simpa [report,h] using hit
    subst out
    have certified := certify_exact h
    refine ⟨certified.1,fun x on => certified.2.1 x on.2,?_⟩
    intro x a onset
    exact ⟨by simp [AffineSystem.Holds],
      certified.2.2 _ ((PrivatePivotBinaryInterface.raw_eval used x a).mpr onset)⟩

def prepare (q : Query) : Option State := AffinePairPackets.merge ((blocks q).map report)

theorem prepare_exact {q : Query} {out : State} (hit : prepare q = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ (Satisfiable out ↔ q.1.Satisfiable) :=
  AffinePairPackets.merge_exact hit (fun _ used _ => report_exact used)

def decideCut (q : Query) : Option Bool := (prepare q).bind AffinePairPackets.finish

theorem cut_exact {q : Query} {ans : Bool} (got : decideCut q = some ans) :
    ans = true ↔ q.1.Satisfiable := by
  obtain ⟨out,built,finished⟩ := Option.bind_eq_some_iff.mp got
  exact (AffinePairPackets.finish_exact finished).trans (prepare_exact built).2

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => BinaryPivotClosurePackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact BinaryPivotClosurePackets.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : c = b := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact ans

theorem extends_one_pivot {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : BinaryPivotClosurePackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (BinaryPivotClosurePackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.ParallelBinaryPivotPackets
