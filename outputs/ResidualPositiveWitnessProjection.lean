import ResidualSignedIncidenceProjectionNative

/-! Project singly owned names in positive rows while keeping all other names exterior. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal.SignedIncidence.Components
  (compileWith compile_with_exact compile_with_exterior compile_with_poly)

set_option maxHeartbeats 1500000

def positiveRows (f : CNF Nat) : CNF Nat := f.filter (List.all · Prod.snd)

def targets (f : CNF Nat) : Names := (inside f).filter (positiveRows f).distinctVars.contains

theorem target_exact {f : CNF Nat} {v : Nat} : v ∈ targets f ↔ v ∈ inside f ∧
    ∃ r ∈ f, (∀ l ∈ r,l.2 = true) ∧ (v,true) ∈ r := by
  simp only [targets,List.mem_filter,List.contains_iff_mem,CNF.mem_distinctVars,CNF.mem_vars,positiveRows,
    List.all_eq_true]
  constructor
  · rintro ⟨scope,r,⟨hr,positive⟩,b,hit⟩
    have bit : b = true := positive (v,b) hit
    exact ⟨scope,r,hr,positive,bit ▸ hit⟩
  · rintro ⟨scope,r,hr,positive,hit⟩
    exact ⟨scope,r,⟨hr,positive⟩,true,hit⟩

def project (f : CNF Nat) : CNF Nat := compileWith (f,targets f)

theorem project_exact (f : CNF Nat) (a : Nat → Bool) : (project f).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v ∉ targets f,b v = a v) ∧ f.eval b = true :=
  compile_with_exact (q := (f,targets f)) (fun _ seen => (List.mem_filter.mp seen).1) a

theorem project_sat (f : CNF Nat) : (project f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (project_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(project_exact f a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩

theorem target_removed {f : CNF Nat} {v : Nat} (inside : v ∈ targets f) : v ∉ (project f).vars := by
  intro seen
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp seen
  exact compile_with_exterior (q := (f,targets f)) hr used inside

private abbrev C := encCNF
private abbrev K := encList encNat
private abbrev P := encPair K K
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit

theorem targets_poly : ComputableInPolyTime targets C K := by
  have rowTest : ComputableInPolyTime (List.all · Prod.snd) R encBool :=
    allWithInput id' (snd R L).snd'
  have positive : ComputableInPolyTime positiveRows C C := filter rowTest
  have collect := (CNF.computableInPolyTime_distinctVars encNat).comp positive
  have choose := filterWithInput (test := fun (p : Names × Names) v => p.2.contains v)
    (fst K K) (contains (fst P encNat).snd' (snd P encNat))
  exact (choose.comp (inside_poly.prod collect)).of_enc_eq (fun _ => rfl)

theorem project_poly : ComputableInPolyTime project encCNF encCNF :=
  (compile_with_poly.comp (id'.prod targets_poly)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness
