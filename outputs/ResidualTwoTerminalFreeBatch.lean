import ResidualOneTerminalBatchNative
import ResidualTwoTerminalNative

/-! Reuse the exact batch erasure for interiors with two boundary variables. -/
namespace CanonicalResidual.TwoTerminal.FreeBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OneTerminalBatch (Free)

set_option maxHeartbeats 1050000

def check (cap : Nat) (f : CNF Nat) (q : Region) : Bool :=
  valid cap f q && (summary cap f q.1 q.2).isEmpty

theorem check_free {cap : Nat} {f : CNF Nat} {q : Region} (found : check cap f q = true) : Free f q.2 := by
  obtain ⟨validRegion,empty⟩ := Bool.and_eq_true_iff.mp found
  have allowed := (valid_iff ..).mp validRegion
  have cleared : summary cap f q.1 q.2 = [] := List.isEmpty_iff.mp empty
  intro a
  have accepted := (summary_eval cap f q.1 q.2 a).mp (by simp [cleared])
  have model := (scan_false_iff_sat (specification_small allowed (a q.1.1) (a q.1.2))).mp accepted
  exact (specification_extends allowed.1 allowed.2.1 allowed.2.2.1 allowed.2.2.2.2.2.2 a).mp model

theorem check_of_free {cap : Nat} {f : CNF Nat} {q : Region} (allowed : Allowed f cap q.1 q.2)
    (safe : Free f q.2) : check cap f q = true := by
  have accepts (p : Bool × Bool) : Probe.scan cap (specification f q.1 q.2 p.1 p.2) = false := by
    let a (v : Nat) := if v = q.1.1 then p.1 else p.2
    have first : a q.1.1 = p.1 := by simp [a]
    have second : a q.1.2 = p.2 := by simp [a,Ne.symm allowed.1]
    have model := (specification_extends allowed.1 allowed.2.1 allowed.2.2.1 allowed.2.2.2.2.2.2 a).mpr (safe a)
    rw [first,second] at model
    exact (scan_false_iff_sat (specification_small allowed p.1 p.2)).mpr model
  have cleared : summary cap f q.1 q.2 = [] := by
    unfold summary
    rw [List.filter_eq_nil_iff.mpr (fun p _ rejected => Bool.false_ne_true ((accepts p).symm.trans rejected))]
    rfl
  simp [check,(valid_iff ..).mpr allowed,cleared]

def selected (cap : Nat) (f : CNF Nat) : List Region :=
  ((candidates cap f).dedup).filter (check cap f)

def run (cap : Nat) (f : CNF Nat) : CNF Nat := outsideRows f ((selected cap f).map Prod.snd).flatten

theorem run_exact (cap : Nat) (f : CNF Nat) (a : Nat → Bool) : (run cap f).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v ∉ ((selected cap f).map Prod.snd).flatten,b v = a v) ∧ f.eval b = true := by
  apply OneTerminalBatch.batch_exact
  intro inside used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  exact check_free (List.mem_filter.mp hr).2

theorem run_sat (cap : Nat) (f : CNF Nat) : (run cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (run_exact cap f a).mp h
    exact ⟨b,yes⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(run_exact cap f a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

theorem discovery_bound (cap : Nat) (f : CNF Nat) :
    ((candidates cap f).dedup).Nodup ∧ ((candidates cap f).dedup).length ≤ f.numVars ^ 3 := by
  rw [← candidates_length]
  exact ⟨List.nodup_dedup _, (List.dedup_sublist _).length_le⟩

private abbrev C := encCNF
private abbrev B := encBool
private abbrev NS := encList encNat
private abbrev E := encPair (encPair encNat encNat) NS
private abbrev I := encPair C E

theorem check_poly (cap : Nat) : ComputableInPolyTime (fun p : CNF Nat × Region => check cap p.1 p.2) I B := by
  have lengthPoly := (length_list BatchBinary.encRow).comp (summary_poly cap)
  have empty := beq lengthPoly (const 0)
  apply (bool_and' (valid_poly cap) empty).of_enc_eq
  intro p
  cases h : summary cap p.1 p.2.1 p.2.2 <;> simp [Function.comp_apply,check,h]

theorem selected_poly (cap : Nat) : ComputableInPolyTime (selected cap) C (encList E) :=
  filterWithInput ((AutarkyProfile.dedup_poly E).comp (candidates_poly cap)) (check_poly cap)

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) C C := by
  have projection := (map (snd (encPair encNat encNat) NS)).comp (selected_poly cap)
  have merged := (flatten encNat).comp projection
  exact (outsideRows_poly.comp (id'.prod merged)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.TwoTerminal.FreeBatch
