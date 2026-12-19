import ResidualCyclicWindowAffineLocalRebase
import CslibFrontier.Algorithms.Lean.TwoSAT

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append select)
open TwoTerminal (Names)
namespace BinaryCheck
export CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets (check check_exact check_poly)
end BinaryCheck

set_option maxHeartbeats 3200000
set_option maxRecDepth 17000

def confined (g : Names) (e : Eqn) : Bool :=
  e.vars.all g.contains || e.vars.all (fun v => !g.contains v)

theorem confined_exact (g : Names) (e : Eqn) : confined g e = true ↔ OnSide g e := by
  simp [confined,OnSide,List.all_eq_true,Bool.eq_false_iff]
  rfl

def encodes (e : Eqn) : CNF Nat := Cofactor.AffineHorn.linkRows e.vars e.rhs



private def twoSatShared (f : CNF Nat) : Bool :=
  (Cslib.Algorithms.Lean.TwoSAT.solveNat f).isSome

private theorem twoSatShared_eq (f : CNF Nat) : twoSatShared f = TwoSAT.solve f :=
  Bool.eq_iff_iff.mpr ((Cslib.Algorithms.Lean.TwoSAT.isSome_solveNat_iff f).trans
    (TwoSAT.solve_eq_true_iff_mem f).symm)

def checksClauses (cs f : CNF Nat) : Bool :=
  cs.all fun c => !twoSatShared (AffineCertificate.assumptions c ++ f)

theorem checksClauses_eq (cs f : CNF Nat) : checksClauses cs f = BinaryCheck.check cs f := by
  change cs.all (fun c => !twoSatShared (AffineCertificate.assumptions c ++ f)) =
    cs.all (fun c => !TwoSAT.solve (AffineCertificate.assumptions c ++ f))
  exact congrArg cs.all (funext fun _ => congrArg Bool.not (twoSatShared_eq _))


def checks (f : CNF Nat) (e : Eqn) : Bool :=
  decide (e.vars.length ≤ 2) && checksClauses (encodes e) f

theorem checks_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) {e : Eqn}
    (narrow : e.vars.length ≤ 2) :
    checks f e = true ↔ ∀ a,f.eval a = true → e.Holds a := by
  simp only [checks,narrow,decide_true,Bool.true_and,checksClauses_eq,BinaryCheck.check_exact width]
  exact forall_congr' fun a => imp_congr_right fun _ =>
    Cofactor.AffineHorn.linkRows_exact e.vars narrow e.rhs a


abbrev Catalog := State × Rows

def prepare (s : State) : Catalog :=
  (s,(AffineWidthTwo.candidates s.1).filter (checks s.2))

def Valid (p : Catalog) : Prop :=
  ∀ a,p.1.2.eval a = true → p.2.Holds a

theorem prepare_valid (s : State) (width : ∀ c ∈ s.2,c.length ≤ 2) : Valid (prepare s) := by
  intro a body e he
  have passed := (List.mem_filter.mp he).2
  have narrow : e.vars.length ≤ 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp passed).1
  exact (checks_exact width narrow).mp passed a body

def added (p : Catalog) (g : Names) : Rows :=
  select (CutStream.cutBoard p.1.1 g) (p.2.filter (confined g))

def strengthen (p : Catalog) (g : Names) : State := (p.1.1 ++ added p g,p.1.2)

private theorem added_scoped (p : Catalog) (g : Names) : added p g ⊆ p.2.filter (confined g) :=
  fun _ used => List.mem_reverse.mp ((AffineRelativeBasis.select_sublist _ _).subset used)

theorem added_local (p : Catalog) (g : Names) : ∀ e ∈ added p g,OnSide g e := by
  intro e he
  exact (confined_exact _ _).mp (List.mem_filter.mp (added_scoped p g he)).2

theorem board_recovers_local (p : Catalog) (g : Names) {a : Nat → Bool}
    (new : (CutStream.cutBoard (strengthen p g).1 g).Holds a) :
    AffineSystem.Holds (p.2.filter (confined g)) a :=
  (AffineRelativeBasis.select_exact (CutStream.cutBoard p.1.1 g) (p.2.filter (confined g)) a
    (base_mono (es := p.1.1) (extra := added p g) new)).mp (local_board (added_local p g) new)


theorem strengthen_models (p : Catalog) (g : Names) (valid : Valid p) (a : Nat → Bool) :
    (strengthen p g).1.Holds a ∧ (strengthen p g).2.eval a = true ↔
    p.1.1.Holds a ∧ p.1.2.eval a = true := by
  change (p.1.1 ++ added p g).Holds a ∧ p.1.2.eval a = true ↔ _
  rw [holds_append]
  exact ⟨fun ⟨⟨orig,_⟩,clauses⟩ => ⟨orig,clauses⟩,
    fun ⟨orig,clauses⟩ => ⟨⟨orig,fun e he => valid a clauses e (List.mem_filter.mp (added_scoped p g he)).1⟩,clauses⟩⟩

theorem strengthen_exact (p : Catalog) (g : Names) (valid : Valid p) :
    Satisfiable (strengthen p g) ↔ Satisfiable p.1 :=
  exists_congr (strengthen_models p g valid)

theorem strengthen_rank (p : Catalog) (g : Names) (live : XORSAT.Satisfiable (strengthen p g).1) :
    (CutStream.cutRows (strengthen p g).1 g).length =
      (select (CutStream.cutBoard (strengthen p g).1 g) (CutStream.cutRows p.1.1 g)).length :=
  local_rank_exact p.1.1 (added p g) g (added_local p g) live

theorem strengthen_rank_le (p : Catalog) (g : Names) (live : XORSAT.Satisfiable (strengthen p g).1) :
    (CutStream.cutRows (strengthen p g).1 g).length ≤ (CutStream.cutRows p.1.1 g).length :=
  local_rank_le p.1.1 (added p g) g (added_local p g) live

def offer (rankCap localCap : Nat) (p : Catalog) (g : Names) : Option Bool :=
  let enriched := strengthen p g
  if XORSAT.solve enriched.1 then PartialJoin.offer rankCap localCap enriched g else some false

theorem offer_exact {rankCap localCap : Nat} {p : Catalog} {g : Names} {b : Bool}
    (valid : Valid p) (width : ∀ c ∈ p.1.2,c.length ≤ 2)
    (region : CutStream.LocalOn (TwoTerminal.localRows p.1.2 g) g)
    (got : offer rankCap localCap p g = some b) : b = true ↔ Satisfiable p.1 := by
  cases live : XORSAT.solve (strengthen p g).1 with
  | true =>
    have hit : PartialJoin.offer rankCap localCap (strengthen p g) g = some b := by
      simpa only [offer,live,ite_true] using got
    exact (PartialJoin.offer_exact (s := strengthen p g) width region hit).trans (strengthen_exact p g valid)
  | false =>
    have bit : false = b := by simpa [offer,live] using got
    subst b
    apply iff_of_false Bool.false_ne_true
    intro h
    obtain ⟨a,board,_⟩ := (strengthen_exact p g valid).mpr h
    exact Bool.false_ne_true (live.symm.trans ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩))

def pick (rankCap localCap : Nat) (s : State) : Option Bool :=
  let data := prepare s
  (Marginal.layout s).findSome? (offer rankCap localCap data)

theorem pick_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : pick rankCap localCap s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨g,used,hit⟩ := List.exists_of_findSome?_eq_some got
  exact offer_exact (prepare_valid s width) width (CutStream.layout_local used) hit

def solveResidual (rankCap localCap : Nat) (s : State) : Option Bool :=
  (pick rankCap localCap s).orElse fun _ => PartialJoin.solveResidual rankCap localCap s

theorem solveResidual_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : solveResidual rankCap localCap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => pick_exact width)
    (fun _ => PartialJoin.solveResidual_exact width) got

def branch (rankCap localCap n : Nat) (phase : Bool) (es : Rows) : Option Bool :=
  pick rankCap localCap (Orientation.reduced n phase es)

def attempt (rankCap localCap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch rankCap localCap (Boundary.header s) false s.1,
      branch rankCap localCap (Boundary.header s) true s.1)
  else none

private theorem attempt_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap localCap s = some b) : b = true ↔ Satisfiable s := by
  by_cases supported : Orientation.recognized s = true
  · have out : Orientation.merge (branch rankCap localCap (Boundary.header s) false s.1,
        branch rankCap localCap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,supported,ite_true] using hit
    have each (t x : Bool) (got : branch rankCap localCap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (Orientation.reduced (Boundary.header s) t s.1) :=
      pick_exact (Orientation.formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (known : Orientation.merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [Orientation.merge]
    exact (joined (each false) (each true) out).trans
      (Orientation.orientations_exact ((Orientation.recognized_exact s).mp supported)).symm
  · simp [attempt,supported] at hit

def tryCNF (rankCap localCap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rankCap localCap (TwoEdgePaths.image f)).orElse fun _ => PartialJoin.tryCNF rankCap localCap f

theorem tryCNF_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (hit : tryCNF rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f)) (fun _ => PartialJoin.tryCNF_exact) hit

#print axioms tryCNF_exact
#print axioms confined_exact
#print axioms checksClauses_eq
#print axioms checks_exact
#print axioms prepare_valid
#print axioms board_recovers_local
#print axioms strengthen_models
#print axioms strengthen_rank
#print axioms strengthen_rank_le
#print axioms offer_exact
#print axioms pick_exact
#print axioms solveResidual_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LocalRebase
