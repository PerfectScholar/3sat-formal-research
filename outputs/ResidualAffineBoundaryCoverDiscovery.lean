import ResidualAffineBoundaryCoverRawNative
import ResidualAffineBoundaryCoverBatch
import ResidualThreeGuardMatchingScheduleNative

/-! Automatic separator search with exact affine boundary elimination. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Equations encSystem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
open GuardedCoreProjection (Projects)
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1300000

def base (p : Distributed.Network) : Input := (p.1,p.1.distinctVars)

def region (p : Distributed.Network) (f : CNF Nat) : Input := (f,Distributed.boundary p f)

def reports (p : Distributed.Network) : List (Option Equations) :=
  summary (base p) :: p.2.map fun f => summary (region p f)

def compile (p : Distributed.Network) : Option Equations := Batch.assemble (reports p)

def Admitted (q : Input) : Prop := Eligible q ∧ ∃ H, ProjectedAffine q H

def Ready (p : Distributed.Network) : Prop := Admitted (base p) ∧ ∀ f ∈ p.2, Admitted (region p f)

theorem base_exact (p : Distributed.Network) (a : Assignment) :
    Projects (base p).1 (base p).2 a ↔ p.1.eval a = true := by
  constructor
  · rintro ⟨b,model,same⟩
    have eq : p.1.eval b = p.1.eval a := CNF.eval_congr fun v used => same v (CNF.mem_distinctVars.mpr used)
    exact eq ▸ model
  · exact fun on => ⟨a,on,fun _ _ => rfl⟩

theorem reports_exact {p : Distributed.Network} (all : (reports p).all Option.isSome = true) (a : Assignment) :
    AffineSystem.Holds ((reports p).flatMap (·.getD [])) a ↔
      p.1.eval a = true ∧ ∀ f ∈ p.2, Projects f (Distributed.boundary p f) a := by
  have report (q : Input) (listed : summary q ∈ reports p) :
      ((summary q).getD []).Holds a ↔ Projects q.1 q.2 a := by
    have ready := List.all_eq_true.mp all (summary q) listed
    cases h : summary q with
    | none => simp [h] at ready
    | some H => simpa only [h,Option.getD_some] using (summary_exact h).2 a
  have baseReport := (report (base p) List.mem_cons_self).trans (base_exact p a)
  simp only [reports,AffineSystem.Holds,List.forall_mem_flatMap,List.forall_mem_cons,List.forall_mem_map]
  apply and_congr baseReport
  apply forall₂_congr
  intro f used
  exact report (region p f) (List.mem_cons_of_mem _ (List.mem_map_of_mem used))

theorem compile_exact {p : Distributed.Network} {H : Equations} (hit : compile p = some H) (a : Assignment) :
    H.Holds a ↔ ∃ b, (Distributed.formula p).eval b = true ∧ ∀ v, Distributed.Public p v → b v = a v := by
  unfold compile Batch.assemble at hit
  split at hit
  · rename_i all
    obtain rfl := Option.some.inj hit
    exact (reports_exact all a).trans (Distributed.glue a)
  · contradiction

theorem compile_complete (p : Distributed.Network) : (compile p).isSome = true ↔ Ready p := by
  have all : (reports p).all Option.isSome = true ↔ Ready p := by
    simp only [reports,List.all_cons,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map,Ready,Admitted,summary_complete]
  rw [← all]
  unfold compile Batch.assemble
  by_cases h : (reports p).all Option.isSome = true <;> simp [h]

def trial (q : Input) : Option Bool := (compile (Automatic.layout q)).map XORSAT.solve

theorem trial_exact {q : Input} {b : Bool} (hit : trial q = some b) : b = true ↔ q.1.Satisfiable := by
  cases h : compile (Automatic.layout q) with
  | none => simp [trial,h] at hit
  | some H =>
    have reply : XORSAT.solve H = b := by simpa [trial,h] using hit
    have rearranged (a : Assignment) : (Distributed.formula (Automatic.layout q)).eval a = true ↔ q.1.eval a = true := by
      simp only [CNF.eval_eq_true_iff,(Automatic.layout_perm q).mem_iff]
    rw [← reply,XORSAT.solve_eq_true_iff]
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨w,sat,_⟩ := (compile_exact h a).mp model
      exact ⟨w,(rearranged w).mp sat⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(compile_exact h a).mpr ⟨a,(rearranged a).mpr model,fun _ _ => rfl⟩⟩

theorem trial_complete (q : Input) : (trial q).isSome = true ↔ Ready (Automatic.layout q) := by
  rw [← compile_complete]
  cases h : compile (Automatic.layout q) <;> simp [trial,h]

def solve (f : CNF Nat) : Option Bool := (Automatic.candidates f).findSome? fun ports => trial (f,ports)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨ports,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact trial_exact found

theorem solve_complete (f : CNF Nat) : (solve f).isSome = true ↔
    ∃ ports ∈ Automatic.candidates f, Ready (Automatic.layout (f,ports)) := by
  constructor
  · cases h : solve f with
    | none => simp
    | some b =>
      obtain ⟨ports,wanted,hit⟩ := List.exists_of_findSome?_eq_some h
      exact fun _ => ⟨ports,wanted,(trial_complete _).mp (by simp [hit])⟩
  · rintro ⟨ports,wanted,ready⟩
    cases h : solve f with
    | some b => rfl
    | none =>
      have available := (trial_complete _).mpr ready
      have absent := (List.findSome?_eq_none_iff.mp h) ports wanted
      rw [absent] at available
      contradiction

private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev Q := encPair C V
private abbrev Net := Distributed.encNetwork
private abbrev G := encSystem
private abbrev B := encBool
private abbrev O := encOption G
private abbrev Os := encList O

theorem reports_poly : ComputableInPolyTime reports Net Os := by
  let f := fst C (encList C)
  let b := summary_poly.comp (f.prod ((CNF.computableInPolyTime_distinctVars N).comp f))
  let query := (snd Net C).prod Distributed.boundary_poly
  let rest := mapWithInput (f := fun (p : Distributed.Network) r => summary (region p r))
    (snd C (encList C)) (summary_poly.comp query)
  exact cons' b rest

theorem compile_poly : ComputableInPolyTime compile Net O := Batch.assemble_poly.comp reports_poly

attribute [local irreducible] compile Automatic.layout in
theorem trial_poly : ComputableInPolyTime trial Q (encOption B) := by
  let program := compile_poly.comp Automatic.layout_poly
  let answer := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (snd Q G))
  apply (optionElimWithInput (body := fun (_ : Input) H => some (XORSAT.solve H)) program (const none) answer).of_enc_eq
  intro q
  cases h : compile (Automatic.layout q) <;> simp [trial,h]

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  findSome_poly Automatic.candidates_poly trial_poly

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery
