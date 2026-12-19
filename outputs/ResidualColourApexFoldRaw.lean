import ResidualColourApexFold

/-! Recover the three-colour graph only after checking its entire mixed encoding. -/
namespace CanonicalResidual.ColourApexFold

open Cslib.Logic.PL Cslib.Complexity PhaseJoin ProjectionWidth
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 1500000

def palette : List Nat := [0,1,2]
def name (v c : Nat) : Nat := 3*v+c
def parity (v : Nat) : AffineEquation Nat := ⟨palette.map (name v),true⟩
def forbid (x y : Nat) : Clause Nat := [(x,false),(y,false)]
def within (v : Nat) : CNF Nat :=
  [forbid (name v 0) (name v 1),forbid (name v 0) (name v 2),forbid (name v 1) (name v 2)]
def across (e : Edge) : CNF Nat := palette.map fun c => forbid (name e.1 c) (name e.2 c)

def encoding (g : Graph) : Mixed := (g.1.map parity,g.1.flatMap within ++ g.2.flatMap across)

def group (e : AffineEquation Nat) : Nat := e.vars.headD 0 / 3
def key (r : Clause Nat) : Edge := ((r.headD (0,false)).1/3,(r.tail.headD (0,false)).1/3)
def edgeSource (vs : List Nat) (r : Clause Nat) : Bool :=
  let e := key r
  e.1 < e.2 && vs.contains e.1 && vs.contains e.2 && (r == forbid (name e.1 0) (name e.2 0))

def readEdges (vs : List Nat) (f : CNF Nat) : List Edge := (f.filter (edgeSource vs)).map key

def image (s : Mixed) : Graph :=
  let vs := (s.1.map group).dedup
  (vs,readEdges vs s.2)

def sameMembers {α : Type} [BEq α] (xs ys : List α) : Bool := xs.all ys.contains && ys.all xs.contains

def checked (s made : Mixed) : Bool := sameMembers s.1 made.1 && sameMembers s.2 made.2

def readGraph (s : Mixed) : Option Graph :=
  let g := image s
  if checked s (encoding g) then some g else none

theorem same_members_iff {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α} :
    sameMembers xs ys = true ↔ xs ⊆ ys ∧ ys ⊆ xs := by
  simp only [sameMembers,Bool.and_eq_true_iff,List.all_eq_true,List.contains_iff_mem,List.subset_def]

theorem image_scoped (s : Mixed) : ∀ e ∈ (image s).2,e.1 ∈ (image s).1 ∧ e.2 ∈ (image s).1 := by
  intro e used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have tests := (List.mem_filter.mp hr).2
  dsimp only [edgeSource] at tests
  have facts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tests).1
  exact ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp facts.1).2,List.contains_iff_mem.mp facts.2⟩

theorem checked_exact {s made : Mixed} (pass : checked s made = true) (a : Nat → Bool) :
    (s.1.Holds a ∧ s.2.eval a = true) ↔ (made.1.Holds a ∧ made.2.eval a = true) := by
  obtain ⟨eqs,clauses⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨eqOut,eqIn⟩ := same_members_iff.mp eqs
  obtain ⟨cnfOut,cnfIn⟩ := same_members_iff.mp clauses
  exact ⟨fun ⟨board,ordinary⟩ => ⟨fun e used => board e (eqIn used),
    (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp ordinary r (cnfIn used)⟩,
    fun ⟨board,ordinary⟩ => ⟨fun e used => board e (eqOut used),
    (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp ordinary r (cnfOut used)⟩⟩

private theorem palette_bound {c : Nat} (used : c ∈ palette) : c < 3 := by
  simp [palette] at used
  omega

private theorem edge_eval (a : Nat → Bool) (x y : Nat) :
    (forbid x y).eval a = true ↔ ¬ (a x = true ∧ a y = true) := by
  cases hx : a x <;> cases hy : a y <;> simp [forbid,Clause.eval_cons,Literal.eval,hx,hy]

private theorem encoded_colour {g : Graph} (model : Satisfiable (encoding g)) : Colourable g 3 := by
  obtain ⟨a,board,ordinary⟩ := model
  let odd := AffineHallDemands.demand_sound _ board
  have available (v : Nat) (used : v ∈ g.1) : ∃ c : Fin 3,a (name v c.val) = true := by
    have row : AffineHallDemands.positiveDemand (parity v) ∈ AffineHallDemands.demands (encoding g).1 :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem used,rfl⟩)
    obtain ⟨l,inRow,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp odd _ row)
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp inRow
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
    obtain rfl := eq
    exact ⟨⟨c,palette_bound hc⟩,on⟩
  classical
  let colour (v : Nat) : Fin 3 := if h : v ∈ g.1 then Classical.choose (available v h) else 0
  have on (v : Nat) (used : v ∈ g.1) : a (name v (colour v).val) = true := by
    simpa only [colour,dite_eq_left used] using Classical.choose_spec (available v used)
  have notSame (u v : Nat) (hu : u ∈ g.1) (hv : v ∈ g.1) (e : (u,v) ∈ g.2) : colour u ≠ colour v := by
    intro eq
    have hc : (colour u).val ∈ palette := by
      have cap := (colour u).isLt
      simp [palette]
      omega
    have member : forbid (name u (colour u).val) (name v (colour u).val) ∈ (encoding g).2 :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u,v),e,List.mem_map_of_mem hc⟩)
    have valid := (CNF.eval_eq_true_iff ..).mp ordinary _ member
    exact (edge_eval ..).mp valid ⟨on u hu,by rw [eq]; exact on v hv⟩
  refine ⟨colour,fun u hu v hv linked => ?_⟩
  rcases adjacent_iff.mp linked with e | e
  · exact notSame u v hu hv e
  · exact (notSame v u hv hu e).symm

private def assignment (f : Nat → Fin 3) (x : Nat) : Bool := x%3 == (f (x/3)).val

private theorem assignment_at (f : Nat → Fin 3) (v c : Nat) (lt : c < 3) :
    assignment f (name v c) = (c == (f v).val) := by
  have quotient : (name v c)/3 = v := by unfold name; omega
  have residue : (name v c)%3 = c := by unfold name; omega
  simp only [assignment,residue,quotient]

private theorem colour_encoded {g : Graph} (scope : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1)
    (paint : Colourable g 3) : Satisfiable (encoding g) := by
  obtain ⟨f,proper⟩ := paint
  let a := assignment f
  have colAt (v c : Nat) (lt : c < 3) : a (name v c) = (c == (f v).val) := assignment_at f v c lt
  refine ⟨a,?_,?_⟩
  · intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    change ((palette.map (name v)).map a).sum = true
    have casesVal : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 := by have := (f v).isLt; omega
    rcases casesVal with h | h | h <;>
      simp [palette,colAt v 0 (by decide),colAt v 1 (by decide),colAt v 2 (by decide),h] <;> rfl
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rcases List.mem_append.mp used with localEdges | crossEdges
    · obtain ⟨v,_,hr⟩ := List.mem_flatMap.mp localEdges
      have pairs (x y : Nat) (hx : x < 3) (hy : y < 3) (ne : x ≠ y) :
          (forbid (name v x) (name v y)).eval a = true := by
        apply (edge_eval ..).mpr
        rintro ⟨left,right⟩
        exact ne ((beq_iff_eq.mp ((colAt v x hx).symm.trans left)).trans
          (beq_iff_eq.mp ((colAt v y hy).symm.trans right)).symm)
      simp only [within,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact pairs _ _ (by decide) (by decide) (by decide)
    · obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp crossEdges
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
      have inside := scope e he
      have pair := proper e.1 inside.1 e.2 inside.2 (adjacent_iff.mpr (.inl he))
      apply (edge_eval ..).mpr
      rintro ⟨left,right⟩
      have first : c = (f e.1).val := beq_iff_eq.mp ((colAt e.1 c (palette_bound hc)).symm.trans left)
      have second : c = (f e.2).val := beq_iff_eq.mp ((colAt e.2 c (palette_bound hc)).symm.trans right)
      exact pair (Fin.ext (first.symm.trans second))

theorem encoding_exact {g : Graph} (scope : ∀ e ∈ g.2,e.1 ∈ g.1 ∧ e.2 ∈ g.1) :
    Satisfiable (encoding g) ↔ Colourable g 3 := ⟨encoded_colour,colour_encoded scope⟩

theorem read_graph_exact {s : Mixed} {g : Graph} (found : readGraph s = some g) :
    Satisfiable s ↔ Colourable g 3 := by
  simp only [readGraph] at found
  split at found
  · rename_i pass
    obtain rfl := Option.some.inj found
    exact (exists_congr (checked_exact pass)).trans (encoding_exact (image_scoped s))
  · contradiction

def attempt (s : Mixed) : Option Bool := (readGraph s).bind solveGraph

theorem attempt_exact {s : Mixed} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  unfold attempt at hit
  cases checked : readGraph s with
  | none => simp [checked] at hit
  | some g =>
    have solved : solveGraph g = some b := by simpa [checked] using hit
    exact (solve_graph_exact solved).trans (read_graph_exact checked).symm

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (Raw.decode f)).orElse fun _ => AffineHallDemands.DemandGrounding.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact AffineHallDemands.DemandGrounding.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : AffineHallDemands.DemandGrounding.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (AffineHallDemands.DemandGrounding.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.ColourApexFold
