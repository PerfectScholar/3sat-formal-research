import ResidualCyclicWindowRelativeBinarySeparatorRankTripleSubbatch
import ResidualTernaryBoundaryLiftNative

/-! Reuse private names to contract complete three-port tables outside the direct image. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleLift

open Cslib.Logic.PL
open PhaseJoin PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names outsideRows mem_outside)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open TernaryMixedRelation (pointOf)
open TripleBatch (Group Ports Request Assembly erased joined)

namespace Compiler
export CanonicalResidual.TernaryMixedRelation.Lift
  (Naming compile compile_forward compile_lift compile_shape encNaming compile_poly)
end Compiler

set_option maxRecDepth 15000
set_option maxHeartbeats 3200000

def chooseNames (p : Ports) (ns : Names) : Option Compiler.Naming :=
  if 3 ≤ ns.length then some (p,ns.getD 0 0,ns.getD 1 0) else none

theorem chooseNames_data {p : Ports} {xs : Names} {w : Compiler.Naming}
    (unique : xs.Nodup) (hit : chooseNames p xs = some w) :
    w.1 = p ∧ 3 ≤ xs.length ∧ w.2.1 ∈ xs ∧ w.2.2 ∈ xs ∧ w.2.1 ≠ w.2.2 := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
  · simp [chooseNames] at hit
  · simp [chooseNames] at hit
  · simp [chooseNames] at hit
  · have eq : (p,a,b) = w := Option.some.inj (by simpa [chooseNames] using hit)
    subst w
    have apart : a ≠ b := fun same => (List.nodup_cons.mp unique).1 (List.mem_cons.mpr (.inl same))
    simp [apart]

abbrev Prepared := List Group × (Nat × State)

def assemble (p : Ports) (gs : List Group) : Option Prepared :=
  if TripleBatch.Encoding.complete (joined gs) then
    (chooseNames p (erased gs).dedup).map fun w => (gs,Compiler.compile w (TripleBatch.Encoding.admitted (joined gs)))
  else none

def prepare (cap : Nat) (q : Request) : Option Prepared := assemble q.2 (TripleBatch.reports cap q)

def assembly (p : Prepared) : Assembly := (p.1,p.2.2)

private theorem prepare_data {cap : Nat} {q : Request} {p : Prepared} (hit : prepare cap q = some p) :
    p.1 = TripleBatch.reports cap q ∧ TripleBatch.Encoding.complete (joined p.1) = true ∧
    ∃ w, chooseNames q.2 (erased p.1).dedup = some w ∧
      p.2 = Compiler.compile w (TripleBatch.Encoding.admitted (joined p.1)) := by
  unfold prepare assemble at hit
  split at hit
  · rename_i full
    obtain ⟨w,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨rfl,full,w,chosen,rfl⟩
  · contradiction

theorem offPorts {q : Request} {gs : List Group} (valid : TripleBatch.Valid q gs) {i : Nat}
    (private_ : i ∈ erased gs) : i ∉ AffineScopedShortening.labels q.2 := by
  obtain ⟨ns,listed,used⟩ := List.mem_flatten.mp private_
  obtain ⟨g,inList,rfl⟩ := List.mem_map.mp listed
  have active := Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp (valid g inList).1) used)
  simpa using (List.mem_filter.mp active.2).2

theorem replace_projected {cap : Nat} {q : Request} {p : Prepared} (hit : prepare cap q = some p)
    (a : Nat → Bool) :
    (∃ b,Model (TripleBatch.replace q.1 (assembly p)) b ∧ ∀ i ∉ erased p.1,b i = a i) ↔
      (∃ b,Model q.1 b ∧ ∀ i ∉ erased p.1,b i = a i) := by
  obtain ⟨same,full,w,names,summary⟩ := prepare_data hit
  have valid : TripleBatch.Valid q p.1 := by rw [same]; exact TripleBatch.reports_valid cap q
  obtain ⟨ports,_,left,right,apart⟩ := chooseNames_data (List.nodup_dedup _) names
  have vl := List.mem_dedup.mp left
  have vr := List.mem_dedup.mp right
  have sl : w.2.1 ∉ AffineScopedShortening.labels w.1 := by rw [ports]; exact offPorts valid vl
  have sr : w.2.2 ∉ AffineScopedShortening.labels w.1 := by rw [ports]; exact offPorts valid vr
  have compile_eq : p.2.2 = (Compiler.compile w (TripleBatch.Encoding.admitted (joined p.1))).2 :=
    congrArg Prod.snd summary
  constructor
  · rintro ⟨b,holds,agrees⟩
    simp only [assembly,TripleBatch.replace,Model,AffineRelativeBasis.holds_append,CNF.eval_append,
      Bool.and_eq_true,compile_eq] at holds
    obtain ⟨⟨aff,extra⟩,ordinary,outside⟩ := holds
    have allowed := Compiler.compile_forward w _ b ⟨extra,ordinary⟩
    rw [ports] at allowed
    obtain ⟨c,model,corresponds⟩ := (TripleBatch.joined_projection valid full b).mp ⟨aff,allowed,outside⟩
    exact ⟨c,model,fun i hi => (corresponds i hi).trans (agrees i hi)⟩
  · rintro ⟨c,model,agrees⟩
    obtain ⟨_,allowed,_⟩ := (TripleBatch.joined_projection valid full a).mpr ⟨c,model,agrees⟩
    have yes : (TripleBatch.Encoding.admitted (joined p.1)).contains (pointOf w.1 a) = true := by
      rw [ports]; exact allowed
    obtain ⟨b,lifted,unchanged⟩ := Compiler.compile_lift w _ a apart sl sr yes
    have outside (i : Nat) (hi : i ∉ erased p.1) : b i = a i :=
      unchanged i (fun eq => hi (eq ▸ vl)) (fun eq => hi (eq ▸ vr))
    obtain ⟨aff,_,body⟩ := (TripleBatch.joined_projection valid full b).mpr
      ⟨c,model,fun i hi => (agrees i hi).trans (outside i hi).symm⟩
    refine ⟨b,?_ ,outside⟩
    simp only [assembly,TripleBatch.replace,Model,AffineRelativeBasis.holds_append,CNF.eval_append,
      Bool.and_eq_true,compile_eq]
    exact ⟨⟨aff,lifted.1⟩,lifted.2,body⟩

theorem replace_sat {cap : Nat} {q : Request} {p : Prepared} (hit : prepare cap q = some p) :
    Satisfiable (TripleBatch.replace q.1 (assembly p)) ↔ Satisfiable q.1 := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,holds,_⟩ := (replace_projected hit a).mp ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,holds⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,holds,_⟩ := (replace_projected hit a).mpr ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,holds⟩

theorem prepare_budget {cap : Nat} {q : Request} {p : Prepared} (hit : prepare cap q = some p) :
    p.2.1 ≤ 2 ∧ p.2.1 < (erased p.1).dedup.length ∧ Small p.2.2.2 := by
  obtain ⟨_,_,w,chosen,summary⟩ := prepare_data hit
  obtain ⟨_,lower,_,_,_⟩ := chooseNames_data (List.nodup_dedup _) chosen
  rw [summary]
  have ⟨bound,width⟩ := Compiler.compile_shape w (TripleBatch.Encoding.admitted (joined p.1))
  exact ⟨bound,by omega,width⟩

def tryPorts (cap : Nat) (q : Request) : Option Bool :=
  (prepare cap q).bind fun p => JointSaturation.solveFixed cap (TripleBatch.replace q.1 (assembly p))

theorem tryPorts_exact {cap : Nat} {q : Request} {b : Bool} (small : Small q.1.2)
    (out : tryPorts cap q = some b) : b = true ↔ Satisfiable q.1 := by
  obtain ⟨p,found,h⟩ := Option.bind_eq_some_iff.mp out
  have width : Small (TripleBatch.replace q.1 (assembly p)).2 := by
    intro r hr
    rcases List.mem_append.mp hr with added | kept
    · exact (prepare_budget found).2.2 r added
    · exact small r (mem_outside.mp kept).1
  exact (JointSaturation.solveFixed_exact width h).trans (replace_sat found)

def tryTriples (cap : Nat) (s : State) : Option Bool :=
  (TripleBatch.Geometry.candidates (candidates s)).findSome? fun p => tryPorts cap (s,p)

theorem tryTriples_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : tryTriples cap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some out
  exact tryPorts_exact (q := (s,p)) small hit


def tryFromReports (cap : Nat) (q : Request) (gs : List Group) : Option Bool :=
  (TripleSubbatch.solveAssembly cap q.1 (TripleSubbatch.fromReports q.2 gs)).orElse (fun _ =>
    (TripleSubbatch.solveAssembly cap q.1 (TripleSubbatch.best q.2 gs)).orElse (fun _ =>
      (assemble q.2 gs).bind fun p => JointSaturation.solveFixed cap (TripleBatch.replace q.1 (assembly p))))

def tryPortsShared (cap : Nat) (q : Request) : Option Bool :=
  tryFromReports cap q (TripleBatch.reports cap q)

theorem tryPortsShared_exact {cap : Nat} {q : Request} {b : Bool} (small : Small q.1.2)
    (out : tryPortsShared cap q = some b) : b = true ↔ Satisfiable q.1 := by
  have assoc (a b c : Option Bool) : a.orElse (fun _ => b.orElse (fun _ => c)) =
      (a.orElse (fun _ => b)).orElse (fun _ => c) := by cases a <;> rfl
  unfold tryPortsShared tryFromReports at out
  rw [assoc] at out
  change (TripleSubbatch.tryPorts cap q).orElse (fun _ => tryPorts cap q) = some b at out
  exact BinaryTorsoPath.Mixed.orElse_sound (fun _ => TripleSubbatch.tryPorts_exact small)
    (fun _ => tryPorts_exact small) out

theorem tryPortsShared_retains {cap : Nat} {q : Request} {b : Bool} (old : TripleSubbatch.tryPorts cap q = some b) :
    tryPortsShared cap q = some b := by
  have assoc (a c d : Option Bool) : a.orElse (fun _ => c.orElse (fun _ => d)) =
      (a.orElse (fun _ => c)).orElse (fun _ => d) := by cases a <;> rfl
  unfold tryPortsShared tryFromReports
  rw [assoc]
  change (TripleSubbatch.tryPorts cap q).orElse (fun _ => tryPorts cap q) = some b
  rw [old]
  rfl

def tryTriplesShared (cap : Nat) (s : State) : Option Bool :=
  (TripleBatch.Geometry.candidates (candidates s)).findSome? fun p => tryPortsShared cap (s,p)

theorem tryTriplesShared_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : tryTriplesShared cap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some out
  exact tryPortsShared_exact (q := (s,p)) small hit

theorem tryTriplesShared_retains {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (old : TripleSubbatch.tryTriples cap s = some b) : tryTriplesShared cap s = some b := by
  cases out : tryTriplesShared cap s with
  | none =>
    obtain ⟨p,hit,prior⟩ := List.exists_of_findSome?_eq_some old
    have answer := tryPortsShared_retains (q := (s,p)) prior
    have absent := List.findSome?_eq_none_iff.mp out p hit
    rw [answer] at absent
    contradiction
  | some a =>
    have same := Bool.eq_iff_iff.mpr ((tryTriplesShared_exact small out).trans
      (TripleSubbatch.tryTriples_exact small old).symm)
    exact congrArg some same

#print axioms replace_projected
#print axioms prepare_budget
#print axioms tryTriplesShared_exact
#print axioms tryTriplesShared_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleLift
