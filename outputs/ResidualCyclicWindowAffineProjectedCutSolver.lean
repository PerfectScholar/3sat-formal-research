import ResidualCyclicWindowAffineProjectedCut

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)

set_option maxHeartbeats 3200000
set_option maxRecDepth 17000

def check (o : Oracle) (e : Eqn) : Bool :=
  decide (e.vars.length ≤ 2) && (LocalRebase.encodes e).all (clauseCheck o)

private theorem encoded_width (e : Eqn) : ∀ c ∈ LocalRebase.encodes e,c.length ≤ 2 := by
  rcases e with ⟨vs,b⟩
  rcases vs with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · cases b <;> simp [LocalRebase.encodes,Cofactor.AffineHorn.linkRows]
  · simp [LocalRebase.encodes,Cofactor.AffineHorn.linkRows]
  · simp [LocalRebase.encodes,Cofactor.AffineHorn.linkRows]
  · simp [LocalRebase.encodes,Cofactor.AffineHorn.linkRows]

theorem check_eq {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) (e : Eqn) :
    check (GuardImplicationTable.build f) e = LocalRebase.checks f e := by
  have each (c : Clause Nat) (used : c ∈ LocalRebase.encodes e) :
      clauseCheck (GuardImplicationTable.build f) c = BinaryExactClosurePackets.entails f c :=
    Bool.eq_iff_iff.mpr ((clauseCheck_exact width c (encoded_width e c used)).trans
      (BinaryExactClosurePackets.entails_exact width c).symm)
  unfold check LocalRebase.checks
  rw [LocalRebase.checksClauses_eq]
  unfold LocalRebase.BinaryCheck.check
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h c hc => (each c hc) ▸ h c hc,fun h c hc => (each c hc).symm ▸ h c hc⟩

abbrev Cache := State × (Oracle × Rows)

def prepare (s : State) : Cache :=
  let o := GuardImplicationTable.build s.2
  (s,(o,(AffineWidthTwo.candidates s.1).filter (check o)))

theorem facts_exact (s : State) (width : ∀ c ∈ s.2,c.length ≤ 2) :
    (prepare s).2.2 = (LocalRebase.prepare s).2 := by
  change (AffineWidthTwo.candidates s.1).filter (check (GuardImplicationTable.build s.2)) =
    (AffineWidthTwo.candidates s.1).filter (LocalRebase.checks s.2)
  apply List.filter_congr
  intro e _
  exact check_eq width e

private theorem candidate_scope {es : Rows} {e : Eqn}
    (listed : e ∈ AffineWidthTwo.candidates es) : e.vars ⊆ XORSAT.labels es := by
  obtain ⟨vs,used,formed⟩ := List.mem_flatMap.mp listed
  have all : vs ⊆ XORSAT.labels es := by
    rcases List.mem_cons.mp used with rfl | rest
    · simp
    rcases List.mem_append.mp rest with one | pair
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp one
      intro w hw
      exact (List.mem_singleton.mp hw).symm ▸ hv
    · obtain ⟨u,hu,chosen⟩ := List.mem_flatMap.mp pair
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp chosen
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      exact hw.elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hv)
  simp only [AffineWidthTwo.alternatives,List.mem_cons,List.not_mem_nil,or_false] at formed
  rcases formed with rfl | rfl <;> exact all

def catalog (p : Cache) (g : Names) : LocalRebase.Catalog := (trim p.1 p.2.1 g,p.2.2)

theorem catalog_valid (s : State) {g : Names} (width : ∀ c ∈ s.2,c.length ≤ 2)
    (locality : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) :
    LocalRebase.Valid (catalog (prepare s) g) := by
  intro a body e used
  obtain ⟨b,model,readout⟩ := (trim_body s width locality a).mp body
  have old : e ∈ (LocalRebase.prepare s).2 := facts_exact s width ▸ used
  have labels := candidate_scope (List.mem_filter.mp old).1
  have trueB := LocalRebase.prepare_valid s width b model e old
  exact eqn_carry (fun v hv => (readout v (labels hv)).symm) trueB

theorem same_cut_board (s : State) (g : Names) (width : ∀ c ∈ s.2,c.length ≤ 2) :
    (LocalRebase.strengthen (catalog (prepare s) g) g).1 =
      (LocalRebase.strengthen (LocalRebase.prepare s) g).1 := by
  change (s.1 ++ AffineRelativeBasis.select (CutStream.cutBoard s.1 g) ((prepare s).2.2.filter (LocalRebase.confined g))) =
    (s.1 ++ AffineRelativeBasis.select (CutStream.cutBoard s.1 g) ((LocalRebase.prepare s).2.filter (LocalRebase.confined g)))
  rw [facts_exact s width]


def offer (rankCap localCap : Nat) (p : Cache) (g : Names) : Option Bool :=
  LocalRebase.offer rankCap localCap (catalog p g) g

theorem offer_exact {rankCap localCap : Nat} {s : State} {g : Names} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (region : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (got : offer rankCap localCap (prepare s) g = some b) : b = true ↔ Satisfiable s :=
  (LocalRebase.offer_exact (catalog_valid s width region) (trim_width s g) (trim_local s g) got).trans
    (trim_exact s width region)

def pick (rankCap localCap : Nat) (s : State) : Option Bool :=
  let p := prepare s
  (Marginal.layout s).findSome? (offer rankCap localCap p)

theorem pick_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : pick rankCap localCap s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨g,found,hit⟩ := List.exists_of_findSome?_eq_some got
  exact offer_exact width (CutStream.layout_local found) hit

def solveResidual (rankCap localCap : Nat) (s : State) : Option Bool :=
  (pick rankCap localCap s).orElse fun _ => LocalRebase.solveResidual rankCap localCap s

theorem solveResidual_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ c ∈ s.2,c.length ≤ 2) (got : solveResidual rankCap localCap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => pick_exact width)
    (fun _ => LocalRebase.solveResidual_exact width) got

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
  (attempt rankCap localCap (TwoEdgePaths.image f)).orElse fun _ => LocalRebase.tryCNF rankCap localCap f

theorem tryCNF_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (hit : tryCNF rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f)) (fun _ => LocalRebase.tryCNF_exact) hit

#print axioms tryCNF_exact
#print axioms check_eq
#print axioms facts_exact
#print axioms catalog_valid
#print axioms same_cut_board
#print axioms offer_exact
#print axioms pick_exact
#print axioms solveResidual_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut
