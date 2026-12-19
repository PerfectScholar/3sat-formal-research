import ResidualGuardedLayerBankBranchComponentSolve

/-! Split the private support of a guarded bank, keeping whole guarded plans.
A separator-only constraint is a component of its own. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows mem_local)
open PhaseJoin.Cofactor
open TwoTerminal.SignedIncidence.Components (atSeed discover_mem seed_hit seed_catalogued catalogue_ready)
open ClosedComponentSqueeze (allNames)

set_option maxHeartbeats 1500000

abbrev Request := Query × Names

def layout (p : Request) : CNF Nat := (scopes p.1).map (eraseRow p.2)
def blocks (p : Request) : List Names := ClosedComponentSqueeze.components (layout p)
def extAtom (r : Clause Nat) : Query := ([r],[])
def planAtom (p : Plan) : Query := ([],[p])
def pureExt (p : Request) : CNF Nat := p.1.1.filter (fun r => (eraseRow p.2 r).isEmpty)
def purePlans (p : Request) : Plans := p.1.2.filter (fun g => (eraseRow p.2 g.flatten).isEmpty)
def pieces (p : Request) : List Query :=
  (blocks p).map (part p.1) ++ (pureExt p).map extAtom ++ (purePlans p).map planAtom

def ports (p : Request) : Names := (scopes p.1).distinctVars.filter p.2.contains

def Extends (q : Query) (xs : Names) (a : Assignment) : Prop :=
  ∃ b : Assignment,(∀ x ∈ xs,b x = a x) ∧ Holds q b

theorem mem_ports {q : Query} {xs : Names} {v : Nat} :
    v ∈ ports (q,xs) ↔ v ∈ (scopes q).distinctVars ∧ v ∈ xs := by
  simp [ports,List.mem_filter]

private theorem scopeVars {q : Query} {r : Clause Nat} {l : Literal Nat} (used : r ∈ scopes q) (here : l ∈ r) :
    l.1 ∈ (scopes q).distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,here⟩)

private theorem mem_erase {xs : Names} {r : Clause Nat} {l : Literal Nat} :
    l ∈ eraseRow xs r ↔ l ∈ r ∧ l.1 ∉ xs := by simp [eraseRow,List.mem_filter]

private theorem erase_empty {xs : Names} {r : Clause Nat} (empty : eraseRow xs r = []) {l : Literal Nat}
    (used : l ∈ r) : l.1 ∈ xs := by
  by_contra away
  have hit := mem_erase.mpr ⟨used,away⟩
  rw [empty] at hit
  exact List.not_mem_nil hit

private theorem active_private {p : Request} {r : Clause Nat} {l : Literal Nat} (used : r ∈ scopes p.1)
    (hit : l ∈ r) (away : l.1 ∉ p.2) : l.1 ∈ Blocks.active (allNames (layout p)) := by
  have seen : l.1 ∈ (layout p).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨eraseRow p.2 r,List.mem_map_of_mem used,l.2,mem_erase.mpr ⟨hit,away⟩⟩)
  exact Blocks.mem_active.mpr ⟨seen,seen⟩

theorem block_private {p : Request} {b : Names} (listed : b ∈ blocks p) {v : Nat} (inside : v ∈ b) : v ∉ p.2 := by
  have use := Blocks.block_scope (discover_mem.mp listed) inside
  obtain ⟨r,used,bit,inRow⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (Blocks.mem_active.mp use).1)
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
  exact (mem_erase.mp inRow).2

private theorem owner {p : Request} {b : Names} (listed : b ∈ blocks p) {r : Clause Nat}
    (used : r ∈ scopes p.1) (hits : ∃ l ∈ r,l.1 ∈ b) {l : Literal Nat} (seen : l ∈ r) (away : l.1 ∉ p.2) :
    atSeed (allNames (layout p)) l.1 = b := by
  obtain ⟨w,here,inB⟩ := hits
  have selected : eraseRow p.2 r ∈ localRows (layout p) b :=
    mem_local.mpr ⟨List.mem_map_of_mem used,w,mem_erase.mpr ⟨here,block_private listed inB⟩,inB⟩
  have inside := ClosedComponentSqueeze.components_closed listed selected (mem_erase.mpr ⟨seen,away⟩)
  have live := active_private used seen away
  exact Blocks.overlap_equal (catalogue_ready (allNames (layout p))) (seed_catalogued live)
    (discover_mem.mp listed) (seed_hit live) inside

private theorem destination {p : Request} {r : Clause Nat} (used : r ∈ scopes p.1) :
    eraseRow p.2 r = [] ∨ ∃ b ∈ blocks p,∃ l ∈ r,l.1 ∈ b := by
  by_cases zero : eraseRow p.2 r = []
  · exact .inl zero
  · obtain ⟨l,seen⟩ := List.exists_mem_of_ne_nil (eraseRow p.2 r) zero
    obtain ⟨here,away⟩ := mem_erase.mp seen
    have live := active_private used here away
    exact .inr ⟨_,discover_mem.mpr (seed_catalogued live),l,here,seed_hit live⟩

private theorem piece_model {p : Request} {a : Assignment} (w : Holds p.1 a) {q : Query} (used : q ∈ pieces p) :
    Holds q a := by
  rcases List.mem_append.mp used with before | atomP
  · rcases List.mem_append.mp before with arm | atomR
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp arm
      exact part_of_model w b
    · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp atomR
      have trueR := (CNF.eval_eq_true_iff ..).mp w.1 r (List.mem_filter.mp seen).1
      exact ⟨by simpa [extAtom,CNF.eval_cons,CNF.eval_nil] using trueR,by simp [extAtom]⟩
  · obtain ⟨g,seen,rfl⟩ := List.mem_map.mp atomP
    exact ⟨rfl,by simpa [planAtom] using w.2 g (List.mem_filter.mp seen).1⟩

private theorem arms_member {p : Request} {b : Names} (used : b ∈ blocks p) : part p.1 b ∈ pieces p :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem used))

theorem extends_exact (p : Request) (a : Assignment) :
    Extends p.1 p.2 a ↔ ∀ q ∈ pieces p,Extends q (ports (q,p.2)) a := by
  classical
  constructor
  · rintro ⟨m,agrees,w⟩ q used
    exact ⟨m,fun x hx => agrees x (mem_ports.mp hx).2,piece_model w used⟩
  · intro all
    have pick (b : Names) : ∃ m,b ∈ blocks p → (∀ x ∈ ports (part p.1 b,p.2),m x = a x) ∧ Holds (part p.1 b) m := by
      by_cases listed : b ∈ blocks p
      · obtain ⟨m,yes⟩ := all _ (arms_member listed)
        exact ⟨m,fun _ => yes⟩
      · exact ⟨a,fun h => (listed h).elim⟩
    choose model modelSpec using pick
    let merged (v : Nat) : Bool := if v ∈ p.2 then a v else model (atSeed (allNames (layout p)) v) v
    have read {b : Names} (listed : b ∈ blocks p) {r : Clause Nat} (used : r ∈ scopes p.1)
        (hits : ∃ l ∈ r,l.1 ∈ b) (localScope : r ∈ scopes (part p.1 b)) {l : Literal Nat} (seen : l ∈ r) :
        l.eval merged = l.eval (model b) := by
      by_cases boundary : l.1 ∈ p.2
      · have own := (modelSpec b listed).1 _ (mem_ports.mpr ⟨scopeVars localScope seen,boundary⟩)
        simp [Literal.eval,merged,boundary,own]
      · simp [Literal.eval,merged,boundary,owner listed used hits seen boundary]
    refine ⟨merged,fun v used => by simp [merged,used],(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r used
      have scope := exterior_scope used
      rcases destination (p := p) scope with pure | ⟨b,listed,hits⟩
      · have belongs : extAtom r ∈ pieces p := List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨used,List.isEmpty_iff.mpr pure⟩)))
        obtain ⟨m,equal,w⟩ := all _ belongs
        obtain ⟨l,here,yes⟩ := (Clause.eval_eq_true_iff ..).mp
          ((CNF.eval_eq_true_iff ..).mp w.1 r (List.mem_singleton_self _))
        have onBoundary := erase_empty pure here
        have eq := equal l.1 (mem_ports.mpr
          ⟨scopeVars (exterior_scope (q := extAtom r) (List.mem_singleton_self _)) here,onBoundary⟩)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,here,by simpa [merged,onBoundary,← eq] using yes⟩
      · have within : r ∈ (part p.1 b).1 := mem_local.mpr ⟨used,hits⟩
        have yes := (CNF.eval_eq_true_iff ..).mp (modelSpec b listed).2.1 r within
        obtain ⟨l,lit,test⟩ := (Clause.eval_eq_true_iff ..).mp yes
        have eq := read listed scope hits (exterior_scope within) lit
        have yesLit : l.eval (model b) = true := by simpa only [Literal.eval,beq_iff_eq] using test
        have mergedLit := eq.trans yesLit
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,lit,by simpa only [Literal.eval,beq_iff_eq] using mergedLit⟩
    · intro g used
      have scope := plan_scope used
      rcases destination (p := p) scope with pure | ⟨b,listed,hits⟩
      · have belongs : planAtom g ∈ pieces p := List.mem_append_right _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨used,List.isEmpty_iff.mpr pure⟩))
        obtain ⟨m,equal,w⟩ := all _ belongs
        obtain ⟨r,inside,yes⟩ := w.2 g (List.mem_singleton_self _)
        refine ⟨r,inside,fun l hl => ?_⟩
        have here : l ∈ g.flatten := List.mem_flatten.mpr ⟨r,inside,hl⟩
        have onBoundary := erase_empty pure here
        have eq := equal l.1 (mem_ports.mpr
          ⟨scopeVars (plan_scope (q := planAtom g) (List.mem_singleton_self _)) here,onBoundary⟩)
        simpa only [Literal.eval,merged,ite_eq_left onBoundary,← eq] using yes l hl
      · have within : g ∈ (part p.1 b).2 := mem_plan.mpr ⟨used,hits⟩
        obtain ⟨r,inside,yes⟩ := (modelSpec b listed).2.2 g within
        exact ⟨r,inside,fun l hl =>
          (read listed scope hits (plan_scope within) (List.mem_flatten.mpr ⟨r,inside,hl⟩)).trans (yes l hl)⟩

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor
