import ResidualFanoRectangleTwoPortSummary
import ResidualScopedParallelProjectionNative
import ResidualSignedIncidenceProjectionNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open TwoTerminal (Names localRows mem_local)
open TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready catalogue_closed)
open PhaseJoin.Cofactor (project_exact project_components)
open ProjectionWidth.RelativeBorder.Search (fuel)

set_option maxHeartbeats 2550000
set_option maxRecDepth 7600

abbrev Discovery := PhaseJoin.Cofactor.Trim.Query
abbrev Results := CNF Nat × List (Option (CNF Nat))

def visible (f : CNF Nat) : Names := ScopedParallelProjection.binaryScope f

def hidden (f : CNF Nat) : Discovery :=
  (f,f.distinctVars.filter fun v => !(visible f).contains v)

def parts (f : CNF Nat) : List Names := TwoTerminal.SignedIncidence.Components.discover (hidden f)

def header (f : CNF Nat) : CNF Nat := PhaseJoin.Cofactor.Trim.header (hidden f)

def task (f : CNF Nat) (s : Names) : Task :=
  let g := localRows f s
  (g,g.distinctVars.filter (visible f).contains)

def assemble (q : Results) : Option (CNF Nat) :=
  if q.2.all Option.isSome then some (q.1 ++ q.2.flatMap (fun x => x.getD []))
  else none

def prepare (f : CNF Nat) : Option (CNF Nat) :=
  assemble (header f,(parts f).map (fun s => summary (task f s)))

def decideBinary (g : CNF Nat) : Option Bool :=
  if BinaryInterface.widthCheck g then some (TwoSAT.solve g) else none

def run (f : CNF Nat) : Option Bool := (prepare f).elim none decideBinary

private theorem hidden_exact (f : CNF Nat) (v : Nat) :
    v ∈ (hidden f).2 ↔ v ∈ f.distinctVars ∧ v ∉ visible f := by simp [hidden]

private theorem owned_hidden {f : CNF Nat} {s : Names} (hs : s ∈ parts f) {v : Nat}
    (present : v ∈ s) : v ∈ (hidden f).2 :=
  (PhaseJoin.Cofactor.Blocks.mem_active.mp
    (PhaseJoin.Cofactor.Blocks.block_scope (discover_mem.mp hs) present)).2

private theorem locality {f : CNF Nat} {s : Names} (hs : s ∈ parts f) {v : Nat}
    (present : v ∈ (task f s).1.vars) : v ∈ s ∨ v ∈ (task f s).2 := by
  by_cases showPort : v ∈ visible f
  · exact Or.inr (List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr present,List.contains_iff_mem.mpr showPort⟩)
  · obtain ⟨r,hr,pol,literal⟩ := CNF.mem_vars.mp present
    have used := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,pol,literal⟩)
    exact Or.inl (catalogue_closed (discover_mem.mp hs) r hr (v,pol) literal
      ((hidden_exact f v).mpr ⟨used,showPort⟩))

private theorem agrees_off_part {f : CNF Nat} {s : Names} (hs : s ∈ parts f) (a : Nat → Bool) :
    Admits (task f s) a ↔ ∃ w : Nat → Bool,
      (∀ v ∉ s,w v = a v) ∧ (localRows f s).eval w = true := by
  constructor
  · rintro ⟨w,ports,model⟩
    let patched (v : Nat) := if v ∈ s then w v else a v
    refine ⟨patched,fun v off => ite_eq_right off,?_⟩
    apply (CNF.eval_congr (τ := w) ?_).trans model
    intro v seen
    by_cases inside : v ∈ s
    · exact ite_eq_left inside
    · have agrees := ports v ((locality hs seen).resolve_left inside)
      exact (ite_eq_right inside).trans agrees.symm
  · rintro ⟨w,outside,model⟩
    refine ⟨w,fun v used => outside v ?_,model⟩
    intro inside
    exact ((hidden_exact f v).mp (owned_hidden hs inside)).2
      (List.contains_iff_mem.mp (List.mem_filter.mp used).2)

theorem split_exact (f : CNF Nat) (a : Nat → Bool) :
    (∃ w : Nat → Bool,(∀ v ∉ (hidden f).2,w v = a v) ∧ f.eval w = true) ↔
      (header f).eval a = true ∧ ∀ s ∈ parts f,Admits (task f s) a := by
  let q := hidden f
  have decomposed := PhaseJoin.Cofactor.Blocks.plan_project (fuel q) q a
  rw [project_components (PhaseJoin.Cofactor.Blocks.plan_private (catalogue_ready q))] at decomposed
  simp only [PhaseJoin.Cofactor.Blocks.plan,List.all_cons,PhaseJoin.Cofactor.project,List.all_map,
    Function.comp_def,PhaseJoin.Cofactor.Blocks.piece] at decomposed
  change ((header f).eval a && (PhaseJoin.Cofactor.Blocks.blocks (fuel q) q).all
    (fun s => PhaseJoin.Cofactor.project (localRows f s).eval s a)) =
      PhaseJoin.Cofactor.project f.eval q.2 a at decomposed
  change (∃ w, PhaseJoin.Cofactor.AgreesOutside q.2 w a ∧ f.eval w = true) ↔ _
  rw [← project_exact,← decomposed,Bool.and_eq_true,List.all_eq_true]
  refine and_congr_right fun _ => ?_
  constructor
  · intro all s hs
    exact (agrees_off_part hs a).mpr ((project_exact ..).mp (all s (discover_mem.mp hs)))
  · intro all s hs
    have inside : s ∈ parts f := discover_mem.mpr hs
    exact (project_exact ..).mpr ((agrees_off_part inside a).mp (all s inside))

private theorem prepared_form {f g : CNF Nat} (hit : prepare f = some g) :
    (∀ s ∈ parts f,summary (task f s) = some ((summary (task f s)).getD [])) ∧
      g = header f ++ ((parts f).map (fun s => summary (task f s))).flatMap (fun out => out.getD []) := by
  unfold prepare assemble at hit
  split at hit
  · rename_i known
    refine ⟨fun s hs => ?_,(Option.some.inj hit).symm⟩
    have ok := List.all_eq_true.mp known _ (List.mem_map_of_mem hs)
    cases ans : summary (task f s) with
    | none => simp [ans] at ok
    | some body => rfl
  · contradiction

theorem prepare_exact {f g : CNF Nat} (hit : prepare f = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ w : Nat → Bool,(∀ v ∉ (hidden f).2,w v = a v) ∧ f.eval w = true := by
  obtain ⟨summaries,eq⟩ := prepared_form hit
  rw [split_exact,eq,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff,List.forall_mem_map]
  exact and_congr_right fun _ => forall₂_congr (fun s hs => summary_exact (summaries s hs) a)

theorem prepared_sat {f g : CNF Nat} (hit : prepare f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,_,works⟩ := (prepare_exact hit a).mp model
    exact ⟨w,works⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(prepare_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem prepared_width {f g : CNF Nat} (hit : prepare f = some g)
    (binary : LocalBinary.Binary (header f)) : LocalBinary.Binary g := by
  obtain ⟨summaries,eq⟩ := prepared_form hit
  rw [eq]
  intro r used
  rcases List.mem_append.mp used with base | projected
  · exact binary _ base
  · obtain ⟨out,used,emitted⟩ := List.mem_flatMap.mp projected
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
    exact (summary_size (summaries b hb)).2 _ emitted

theorem prepared_length {f g : CNF Nat} (hit : prepare f = some g) :
    g.length ≤ f.length + 4*(parts f).length := by
  obtain ⟨summaries,eq⟩ := prepared_form hit
  have sums (xs : List Names) (included : xs ⊆ parts f) :
      (xs.flatMap (fun s => (summary (task f s)).getD [])).length ≤ 4*xs.length := by
    induction xs with
    | nil => simp
    | cons s rest ih =>
      have this := (summary_size (summaries s (included List.mem_cons_self))).1
      have others := ih (fun _ h => included (List.mem_cons_of_mem _ h))
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have outside : (header f).length ≤ f.length := List.length_filter_le ..
  rw [eq,List.length_append,List.flatMap_map]
  exact Nat.add_le_add outside (sums _ (fun _ h => h))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) :
    b = true ↔ f.Satisfiable := by
  cases ready : prepare f with
  | none => simp [run,ready] at hit
  | some g =>
    have result : decideBinary g = some b := by simpa [run,ready] using hit
    unfold decideBinary at result
    split at result
    · rename_i size
      rw [← Option.some.inj result,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,
        and_iff_right ((BinaryInterface.widthCheck_iff _).mp size)]
      exact prepared_sat ready
    · contradiction

theorem run_defined {f : CNF Nat} (binary : LocalBinary.Binary (header f))
    (solved : ∀ s ∈ parts f, ∃ g, summary (task f s) = some g) :
    ∃ b,run f = some b ∧ (b = true ↔ f.Satisfiable) := by
  have ready : ((parts f).map (fun s => summary (task f s))).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro row used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
    obtain ⟨g,h⟩ := solved s hs
    simp [h]
  obtain ⟨g,compiled⟩ : ∃ g, prepare f = some g :=
    ⟨header f ++ ((parts f).map (fun s => summary (task f s))).flatMap (fun out => out.getD []),
      by simp [prepare,assemble,ready]⟩
  have checks := (BinaryInterface.widthCheck_iff g).mpr (prepared_width compiled binary)
  have success : run f = some (TwoSAT.solve g) := by simp [run,compiled,decideBinary,checks]
  exact ⟨_,success,run_exact success⟩

private theorem pins_binary {f : CNF Nat} (binary : LocalBinary.Binary f) (p : Clause Nat) :
    LocalBinary.Binary (withPins (f,p)) := by
  intro r used
  rcases List.mem_append.mp used with pins | old
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pins
    exact Nat.le_succ 1
  · exact binary _ old

theorem summary_for_binary {f : CNF Nat} (binary : LocalBinary.Binary f) {ns : Names}
    (short : ns.length ≤ 2) : ∃ g, summary (f,ns) = some g := by
  apply summary_complete short
  intro p _
  have check := (ProjectionWidth.HullSplit.binary_iff _).mpr (pins_binary binary p)
  simp [Compose.localSolve,check]

theorem summary_for_rectangle {base : CNF Nat} (binary : LocalBinary.Binary base) (k : Core)
    {ports : Ports} (activePorts : active ports = true) {ns : List Nat} (short : ns.length ≤ 2) :
    ∃ g, summary (source base k ports,ns) = some g := by
  apply summary_complete short
  intro p _
  let pinBase := withPins (base,p)
  have width : LocalBinary.Binary pinBase := pins_binary binary p
  obtain ⟨b,answer,_⟩ := Auto.run_family_decided width k activePorts
  have same : withPins (source base k ports,p) = source pinBase k ports := by
    simp only [source,withPins,pinBase,List.append_assoc]
  simp [same,Compose.local_preserves answer]

theorem run_for_rectangular_parts {f : CNF Nat} (binary : LocalBinary.Binary (header f))
    (cases : ∀ s ∈ parts f, (task f s).2.length ≤ 2 ∧
      (LocalBinary.Binary (task f s).1 ∨ ∃ base k ports, LocalBinary.Binary base ∧
        active ports = true ∧ (task f s).1 = source base k ports)) :
    ∃ b,run f = some b ∧ (b = true ↔ f.Satisfiable) := by
  apply run_defined binary
  intro s used
  obtain ⟨short,shape⟩ := cases s used
  rcases shape with narrow | ⟨base,k,ports,outer,good,same⟩
  · exact summary_for_binary narrow short
  · have eq : task f s = (source base k ports,(task f s).2) := Prod.ext same rfl
    rw [eq]
    exact summary_for_rectangle outer k good short

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.TwoPort
