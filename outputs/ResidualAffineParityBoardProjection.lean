import ResidualAffineParityInterface

/-! Use affine consequences of the entire board before choosing each region's parity coordinates. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear_add)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (region_closed)

local notation "value" => GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear

def hidden (g : Equations) (ns : Support) : Support :=
  (XORSAT.labels g).filter fun v => !ns.contains v

def projected (g : Equations) (ns : Support) : Equations :=
  AffineRows.project g (hidden g ns)

def interface (g : Equations) (ns : Support) : Equations :=
  interfaceFor g ns (projected g ns)

theorem projected_scope {g : Equations} {ns : Support} :
    ∀ e ∈ projected g ns, e.vars ⊆ ns := by
  intro e used v hv
  by_contra off
  have listed := AffineRows.project_board g (hidden g ns) e used
  have gone : v ∈ hidden g ns := List.mem_filter.mpr ⟨listed.subset hv,by simpa using off⟩
  exact AffineRows.project_omits g (hidden g ns) gone e used hv

theorem projected_preserves {g : Equations} {a : Nat → Bool} (base : g.Holds a) (ns : Support) :
    (projected g ns).Holds a :=
  (AffineRows.project_exact g (hidden g ns) a).mpr ⟨a,fun _ _ => rfl,base⟩

theorem projected_exact (g : Equations) (ns : Support) (a : Nat → Bool) :
    (projected g ns).Holds a ↔ ∃ b, g.Holds b ∧ ∀ v ∈ ns, b v = a v := by
  constructor
  · intro model
    obtain ⟨b,fixed,fit⟩ := (AffineRows.project_exact g (hidden g ns) a).mp model
    refine ⟨b,fit,fun v hv => fixed v ?_⟩
    intro gone
    have excluded := (List.mem_filter.mp gone).2
    exact (by simpa using excluded : v ∉ ns) hv
  · rintro ⟨b,base,agrees⟩ e used
    have eq : e.vars.map b = e.vars.map a :=
      List.map_congr_left (fun v hv => agrees v (projected_scope e used hv))
    have fit := projected_preserves base ns e used
    simpa only [AffineEquation.Holds,eq] using fit

theorem projected_entails_local {g : Equations} {ns : Support} {a : Nat → Bool}
    (model : (projected g ns).Holds a) : (localCore g ns).Holds a := by
  obtain ⟨b,fit,fixed⟩ := (projected_exact g ns a).mp model
  intro e used
  have ⟨source,confined⟩ := List.mem_filter.mp used
  have eq : e.vars.map b = e.vars.map a := List.map_congr_left fun v hv =>
    fixed v (List.contains_iff_mem.mp (List.all_eq_true.mp confined v hv))
  simpa only [AffineEquation.Holds,eq] using fit e source

private theorem directions_entail_local {g : Equations} {ns : Support} {a t : Nat → Bool}
    (base : g.Holds a) (hom : (directions (projected g ns)).Holds t) :
    (directions (localCore g ns)).Holds t := by
  let moved (v : Nat) := t v + a v
  have cancel : (fun v => moved v + a v) = t := by
    funext v
    change (t v + a v) + a v = t v
    cases t v <;> cases a v <;> decide
  have fit : (projected g ns).Holds moved :=
    (translated _ a moved (projected_preserves base ns)).mpr (cancel.symm ▸ hom)
  have local_ := (translated _ a moved (local_core_preserves (ns := ns) base)).mp
    (projected_entails_local fit)
  rwa [cancel] at local_

theorem interface_cap_iff (g : Equations) (ns : Support) (k : Nat) :
    (interface g ns).length ≤ k ↔ ∃ basis : Equations, basis.length ≤ k ∧
      AffineRelativeBasis.Presents (directions (projected g ns)) (g.map (fragment ns)) basis :=
  interface_for_cap_iff g ns (projected g ns) k

theorem rank_le_local {g : Equations} {a : Nat → Bool} (base : g.Holds a) (ns : Support) :
    (interface g ns).length ≤ (ParityInterface.interface g ns).length := by
  refine (interface_cap_iff g ns _).mpr ⟨ParityInterface.interface g ns,le_rfl,?_⟩
  intro t hom
  exact AffineRelativeBasis.select_exact _ _ t (directions_entail_local base hom)

theorem patch_exact {g : Equations} {ns : Support} {a b : Nat → Bool}
    (base : g.Holds a) (local_ : (projected g ns).Holds b) :
    g.Holds (patch ns a b) ↔ ∀ e ∈ interface g ns, value e.vars a = value e.vars b := by
  let t (v : Nat) := b v + a v
  have hom := (translated _ a b (projected_preserves base ns)).mp local_
  have kept : (interface g ns).Holds t ↔ AffineSystem.Holds (g.map (fragment ns)) t :=
    AffineRelativeBasis.select_exact _ _ t hom
  have fragments : AffineSystem.Holds (g.map (fragment ns)) t ↔
      ∀ e ∈ g, value (e.vars.filter ns.contains) t = false := by
    simp only [AffineSystem.Holds,List.forall_mem_map]
    rfl
  have bits : (interface g ns).Holds t ↔ ∀ e ∈ interface g ns, value e.vars a = value e.vars b := by
    have row (e : PhaseJoin.AffineRows.Eqn) (used : e ∈ interface g ns) :
        e.Holds t ↔ value e.vars a = value e.vars b := by
      change value e.vars (fun v => b v + a v) = e.rhs ↔ _
      rw [linear_add,(interface_for_scope used).1]
      cases value e.vars a <;> cases value e.vars b <;> decide
    exact ⟨fun h e he => (row e he).mp (h e he),fun h e he => (row e he).mpr (h e he)⟩
  exact (patch_iff_fragments base).trans (fragments.symm.trans (kept.symm.trans bits))

def packet (s : State) (ns : Support) : Option Equations :=
  let background := projected s.1 ns
  checks (background,localRows s.2 ns) (interfaceFor s.1 ns background)

theorem packet_law (s : State) : PacketsExact s (packet s) := by
  intro ns active summary hit
  change checks (projected s.1 ns,localRows s.2 ns) (interface s.1 ns) = some summary at hit
  refine ⟨checks_scope hit (fun _ he => (interface_for_scope he).2),?_,?_⟩
  · intro a base allowed
    obtain ⟨b,local_,ordinary,same⟩ := (checks_exact hit a).mp allowed
    refine ⟨patch ns a b,(patch_exact base local_).mpr same,?_,?_⟩
    · refine (CNF.eval_congr (fun v hv => ?_)).trans ordinary
      obtain ⟨r,hr,pol,hl⟩ := CNF.mem_vars.mp hv
      have used := region_closed active hr hl
      exact ite_eq_left (List.contains_iff_mem.mpr used)
    · intro v off
      exact ite_eq_right (fun h => off (List.contains_iff_mem.mp h))
  · intro a base ordinary
    exact (checks_exact hit a).mpr ⟨a,projected_preserves base ns,ordinary,fun _ _ => rfl⟩

def compile (s : State) : Option Equations := compileFor s (packet s)

def attempt (s : State) : Option Bool := (compile (BatchRepair.expose s)).map XORSAT.solve

theorem compile_exact {s : State} {g : Equations} (hit : compile s = some g) :
    XORSAT.Satisfiable g ↔ Satisfiable s :=
  compile_for_exact (packet_law s) hit

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨g,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (XORSAT.solve_eq_true_iff _).trans ((compile_exact found).trans (BatchRepair.expose_sat s))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
