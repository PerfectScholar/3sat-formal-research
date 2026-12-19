import ResidualAffinePhaseMaskPentadScan

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn)
open DenialRank (Entails value value_zero)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

def packet (g x y z w : Nat) (last : Bool) : CNF Nat :=
  [[(g,true),(x,false),(y,true)],[(g,true),(x,false),(y,false)],
   [(g,true),(x,true),(z,true)],[(g,true),(z,false),(w,true)],
   [(g,last),(w,false),(x,true)]]

def sample (b : Bool) : CNF Nat := packet 1 2 3 4 5 b

def gate : Eqn := AffineClauseLearning.pin (1,true)

theorem same_ranks (b : Bool) : (sample b).all (fun c => Quartet.eligible ([],c)) = true := by
  cases b <;> decide +kernel

theorem gate_lifts (a : Assignment) (on : a 1 = true) : (sample true).eval a = true := by
  simp [sample,packet,CNF.eval_cons,Clause.eval_cons,Literal.eval,on]

theorem positive_found : inspect ([],sample true) = some gate := by decide +kernel

theorem positive_exact (a : Assignment) : (sample true).eval a = true ↔ gate.Holds a := by
  refine ⟨fun yes => inspect_sound (q := ([],sample true)) positive_found a (by simp [AffineSystem.Holds]) yes,?_⟩
  exact fun yes => gate_lifts a ((AffineClauseLearning.pin_exact ..).mp yes)

theorem reversed_misses : inspect ([],sample false) = none := by decide +kernel

theorem reversed_no_affine {e : Eqn} (on : XORSAT.Satisfiable [e]) (off : XORSAT.Satisfiable [AffineWidthTwo.negate e]) :
    ¬ Entails [] (sample false) e := by
  intro law
  have found := inspect_complete (q := ([],sample false)) (e := e) rfl
    (List.all_eq_true.mp (same_ranks false)) on off law
  simp [reversed_misses] at found

private def assign (x y z w : Bool) : Assignment :=
  fun n => if n == 2 then x else if n == 3 then y else if n == 4 then z else if n == 5 then w else false

private def escapes : List Assignment :=
  [assign true false false false,assign true true false false,assign false false false false,
   assign false false true false,assign false false true true]

theorem omission_escapes (c : Row) (hc : c ∈ sample true) :
    ∃ a : Assignment, a 1 = false ∧ CNF.eval a ((sample true).filter (· != c)) = true := by
  have table : (sample true).all (fun d => escapes.any (fun a => (!a 1) && CNF.eval a ((sample true).filter (· != d)))) = true := by
    decide +kernel
  obtain ⟨a,_,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp table c hc)
  exact ⟨a,by simpa [Bool.and_eq_true] using ((Bool.and_eq_true _ _).mp yes).1,((Bool.and_eq_true _ _).mp yes).2⟩

private theorem no_affine_of_both {f : CNF Nat} {e : Eqn}
    (whole : ∀ a : Assignment, a 1 = true → f.eval a = true)
    (escape : ∃ a : Assignment, a 1 = false ∧ f.eval a = true)
    (opposite : XORSAT.Satisfiable [AffineWidthTwo.negate e]) : ¬ Entails [] f e := by
  intro entails
  let zero : Eqn := ⟨[],false⟩
  have empty (a : Assignment) : AffineSystem.Holds [] a := by simp [AffineSystem.Holds]
  have initial : XORSAT.Satisfiable ([gate] ++ []) :=
    ⟨fun _ => true,(PairHalf.holds_cons ..).mpr ⟨(AffineClauseLearning.pin_exact ..).mpr rfl,empty _⟩⟩
  have implies (a : Assignment) (base : AffineSystem.Holds [] a) (g : AffineSystem.Holds [gate] a) :
      e.Holds a := entails a base (whole a ((AffineClauseLearning.pin_exact ..).mp (g gate List.mem_cons_self)))
  obtain ⟨r,chosen,agrees⟩ := DenialRank.sums_represent initial implies
  have alternatives : r = zero ∨ r = DenialRank.xorRow gate zero := by simpa [DenialRank.sums,zero] using chosen
  have zeroValue (a : Assignment) : value zero a = false := rfl
  rcases alternatives with same | same
  · obtain ⟨w,hw⟩ := opposite
    have no := (AffineWidthTwo.negate_exact ..).mp (hw _ List.mem_cons_self)
    have eq := agrees w (empty w)
    rw [same,zeroValue] at eq
    exact no ((value_zero ..).mp eq.symm)
  · obtain ⟨w,no,yes⟩ := escape
    have eq := agrees w (empty w)
    have unchanged : value gate w + false = value gate w := by cases value gate w <;> decide
    rw [same,DenialRank.value_xor,zeroValue,unchanged,(value_zero e w).mpr (entails w (empty w) yes)] at eq
    exact Bool.false_ne_true (no.symm.trans ((AffineClauseLearning.pin_exact ..).mp ((value_zero ..).mp eq)))

theorem four_cannot_entail {f : CNF Nat} {e : Eqn} (count : f.length ≤ 4)
    (used : f ⊆ sample true) (off : XORSAT.Satisfiable [AffineWidthTwo.negate e]) : ¬ Entails [] f e := by
  classical
  have missing : ∃ c ∈ sample true, c ∉ f := by
    by_contra! all
    have sub : (sample true).toFinset ⊆ f.toFinset := fun c hc =>
      List.mem_toFinset.mpr (all c (List.mem_toFinset.mp hc))
    have actual : (sample true).toFinset.card = 5 := by decide +kernel
    have count' := (Finset.card_le_card sub).trans ((List.toFinset_card_le f).trans count)
    omega
  obtain ⟨c,hc,absent⟩ := missing
  obtain ⟨a,no,yes⟩ := omission_escapes c hc
  have omitted (d : Row) (hd : d ∈ f) : d ∈ (sample true).filter (· != c) :=
    List.mem_filter.mpr ⟨used hd,by simp [show d ≠ c from fun eq => absent (eq ▸ hd)]⟩
  have whole (a : Assignment) (h : a 1 = true) : f.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun d hd => (CNF.eval_eq_true_iff ..).mp (gate_lifts a h) d (used hd))
  exact no_affine_of_both whole ⟨a,no,(CNF.eval_eq_true_iff ..).mpr
    (fun d hd => (CNF.eval_eq_true_iff ..).mp yes d (omitted d hd))⟩ off

def crossing : CNF Nat :=
  [[(2,false),(3,false),(4,true)],[(2,false),(3,false),(4,false)],[(1,true),(2,true),(3,true)],
   [(1,true),(2,true),(3,false)],[(1,true),(2,false),(3,true)]]

theorem crossing_profile : (crossing.filter (confined [] gate)).length = 3 ∧
    ((crossing.take 2).filter (confined [] gate)).isEmpty = true := ⟨by decide +kernel,by decide +kernel⟩

theorem crossing_found : inspect ([],crossing) = some gate := by decide +kernel

theorem crossing_inequivalent : ∃ a : Assignment, gate.Holds a ∧ crossing.eval a = false :=
  ⟨fun _ => true,by decide +kernel,by decide +kernel⟩

def rawInput : Query := MinimumClause.ofCNF (sample true)

theorem sample_compresses : (Feedback.close (Quartet.prepare rawInput)).2.length = 5 ∧
    (Feedback.close (prepare rawInput)).2 = [] := ⟨by decide +kernel,by decide +kernel⟩

theorem sample_decided : solveCNF (sample true) = some true := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad.Controls
