import ResidualAffineBoundarySyndromeGuardPathOneMiddleSerial
import ResidualAffineBoundarySyndromeGuardPathOneMiddleNative
import PvsNPNativeBridge

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle.Serial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open Propagation (Feasible)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Respects active reach_iff_no_model)

set_option maxHeartbeats 900000
set_option maxRecDepth 4200

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev W := encPair (encOption L) E

abbrev encWires := encList W

private theorem arm_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => arm p.1 p.2) (encPair R U) encWires := by
  let row := fst R U
  let first := listHead?WithInput row
  let tail := (listTail L).comp row
  let second := listHead?WithInput tail
  let third := listHead?WithInput ((listTail L).comp tail)
  let double := binary_mul' (const (encOut := N) 2) (unary_to_binary.comp (snd R U))
  let lo := binary_add' double (const 2)
  let hi := binary_add' double (const 3)
  let wireL := first.prod ((const (encOut := N) 0).prod lo)
  let wireM := second.prod (lo.prod hi)
  let wireR := third.prod (hi.prod (const (encOut := N) 1))
  apply (cons' wireL (cons' wireM (cons' wireR (const [])))).of_enc_eq
  rintro ⟨_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩,i⟩ <;> rfl

theorem compile_poly : ComputableInPolyTime compile C encWires := by
  let entry := encPair R U
  exact flatMapWithInput (f := fun (_ : CNF Nat) (p : Clause Nat × Nat) => arm p.1 p.2)
    (zipIdx R) (arm_poly.comp (snd C entry))

def within (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

theorem within_exact (f : CNF Nat) : within f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [within]

def checked (f : CNF Nat) : List Wire := if within f then compile f else compile [[]]

private theorem within_poly : ComputableInPolyTime within C B := by
  have test : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) R B :=
    unary_le' (length_list L) (const 3)
  exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3))
    id' (test.comp (snd C R))

theorem checked_poly : ComputableInPolyTime checked C encWires :=
  within_poly.ite compile_poly (const (compile [[]]))

theorem checked_shape (f : CNF Nat) :
    marked (checked f) = [] ∧ (strip (checked f)).2 = [] := by
  unfold checked
  split <;> exact ⟨compile_marked_empty _,compile_retained_empty _⟩

theorem checked_exact (f : CNF Nat) :
    (∃ a, Feasible (checked f) a) ↔ f ∈ ThreeSAT := by
  change (∃ a, Feasible (checked f) a) ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  by_cases h : within f = true
  · have width := (within_exact _).mp h
    rw [checked,ite_eq_left h,and_iff_right width]
    exact compile_sat width
  · have noWidth : ¬ ∀ r ∈ f, r.length ≤ 3 := fun ok => h ((within_exact _).mpr ok)
    have impossible : ¬ (∃ a, Feasible (compile [[]]) a) := by
      rw [compile_sat (by simp)]
      simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]
    simp [checked,h,noWidth,impossible]

def Language : Set (List Wire) :=
  {ws | marked ws = [] ∧ (strip ws).2 = [] ∧ ∃ a, Feasible ws a}

theorem language_hard : NPHard encWires Language := by
  apply ThreeSAT_npHard.trans ⟨checked,checked_poly,?_⟩
  intro f
  change f ∈ ThreeSAT ↔ marked (checked f) = [] ∧ (strip (checked f)).2 = [] ∧ ∃ a, Feasible (checked f) a
  have shape := checked_shape f
  simpa [shape.1,shape.2] using (checked_exact f).symm

def recover (ws : List Wire) : CNF Nat :=
  let result := strip ws
  if (marked ws).isEmpty && result.2.isEmpty then result.1 else [[]]

theorem recover_poly : ComputableInPolyTime recover encWires C := by
  let region := encPair C encWires
  let input := encPair (encList N) region
  let noMarks := (listIsEmpty' N).comp (fst (encList N) region)
  let result := snd (encList N) region
  let noResidual := (listIsEmpty' W).comp result.snd'
  have choose : ComputableInPolyTime (fun p : List Nat × CNF Nat × List Wire =>
      if p.1.isEmpty && p.2.2.isEmpty then p.2.1 else [[]]) input C :=
    (bool_and' noMarks noResidual).ite result.fst' (const [[]])
  exact choose.comp (marked_poly.prod strip_poly)

theorem recover_exact (ws : List Wire) : recover ws ∈ ThreeSAT ↔ ws ∈ Language := by
  by_cases yes : marked ws = [] ∧ (strip ws).2 = []
  · have recoverBody : recover ws = (strip ws).1 := by simp [recover,yes.1,yes.2]
    have width : ∀ q ∈ (strip ws).1, q.length ≤ 3 := charges_width ws (ports ws)
    have empty (a : Assignment) : Feasible [] a := by
      intro p
      exact (reach_iff_no_model _).mp p ⟨fun v => v == 0,rfl,rfl,by simp [Respects,active]⟩
    have equiv (a : Assignment) : Feasible ws a ↔ (strip ws).1.eval a = true := by
      rw [strip_exact,yes.2,and_iff_left (empty a)]
    rw [recoverBody]
    change ((∀ q ∈ (strip ws).1, q.length ≤ 3) ∧ ∃ a, (strip ws).1.eval a = true) ↔
      marked ws = [] ∧ (strip ws).2 = [] ∧ ∃ a, Feasible ws a
    simp only [yes.1,yes.2,true_and]
    rw [and_iff_right width]
    exact exists_congr (fun a => (equiv a).symm)
  · have answer : recover ws = [[]] := by
      simp only [recover]
      split
      · rename_i empty
        simp only [Bool.and_eq_true,List.isEmpty_iff] at empty
        exact (yes empty).elim
      · rfl
    rw [answer]
    have impossible : ([[]] : CNF Nat) ∉ ThreeSAT := by
      simp [ThreeSAT,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]
    simp [impossible,Language,← and_assoc,yes]

theorem language_complete : NPComplete encWires Language := by
  have back : PolyTimeReducible encWires C Language ThreeSAT :=
    ⟨recover,recover_poly,fun ws => (recover_exact ws).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem P_eq_NP_of_structural_decider (ask : List Wire → Bool)
    (time : ComputableInPolyTime ask encWires B)
    (correct : ∀ ws, marked ws = [] → (strip ws).2 = [] →
      (ask ws = true ↔ ∃ a, Feasible ws a))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ checked) (time.comp checked_poly) _ enc
  intro f
  exact (correct _ (checked_shape f).1 (checked_shape f).2).trans (checked_exact f)

end CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle.Serial
