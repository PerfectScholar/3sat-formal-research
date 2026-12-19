import ResidualAffineSignalExteriorSupportWireEntry

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite)

set_option maxRecDepth 8200
set_option maxHeartbeats 5500000

def forbid (e : Edge) : Clause Nat := [(e.1,false),(e.2,false)]

def frame (ns : Names) (allowed : Edge → Bool) : CNF Nat :=
  ((pairs ns).filter fun e => !allowed e).map forbid

private theorem forbid_exact (e : Edge) (a : Nat → Bool) : (forbid e).eval a = true ↔
    ¬ (a e.1 = true ∧ a e.2 = true) := by
  rcases e with ⟨x,y⟩
  cases h : a x <;> cases k : a y <;> simp [forbid,Clause.eval_cons,Literal.eval,h,k]

theorem frame_width (ns : Names) (allowed : Edge → Bool) : ProjectedPins.Binary (frame ns allowed) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_refl 2

theorem frame_scope (ns : Names) (allowed : Edge → Bool) : (frame ns allowed).vars ⊆ ns := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨⟨x,y⟩,seen,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hx,hy,_⟩ := mem_pairs.mp (List.mem_filter.mp seen).1
  simp only [forbid,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
  exact hl.elim (fun h => h.1.symm ▸ hx) (fun h => h.1.symm ▸ hy)

theorem frame_exact (ns : Names) (allowed : Edge → Bool) (a : Nat → Bool) :
    (frame ns allowed).eval a = true ↔ ∀ e ∈ pairs ns,allowed e = false → ¬ (a e.1 = true ∧ a e.2 = true) := by
  rw [CNF.eval_eq_true_iff]
  simp only [frame,List.forall_mem_map,List.mem_filter,Bool.not_eq_true',and_imp,forbid_exact]

theorem edges_frame {ns : Names} {allowed : Edge → Bool} {x y : Nat} :
    (x,y) ∈ edges (frame ns allowed,ns) ↔ x ∈ ns ∧ y ∈ ns ∧ x < y ∧ allowed (x,y) = true := by
  rw [mem_edges (frame_width ns allowed)]
  constructor
  · rintro ⟨hx,hy,order,a,valid,xt,yt⟩
    refine ⟨hx,hy,order,?_⟩
    cases bit : allowed (x,y)
    · exact ((frame_exact ns allowed a).mp valid (x,y) (mem_pairs.mpr ⟨hx,hy,order⟩) bit ⟨xt,yt⟩).elim
    · rfl
  · rintro ⟨hx,hy,order,yes⟩
    let a := fun v : Nat => v == x || v == y
    refine ⟨hx,hy,order,a,?_,by simp [a],by simp [a]⟩
    apply (frame_exact ns allowed a).mpr
    rintro ⟨u,v⟩ used no ⟨ut,vt⟩
    have sort := (mem_pairs.mp used).2.2
    simp only [a,Bool.or_eq_true,beq_iff_eq] at ut vt
    rcases ut with rfl | rfl <;> rcases vt with rfl | rfl
    · exact lt_irrefl _ sort
    · exact (by decide : true ≠ false) (yes.symm.trans no)
    · exact (not_lt_of_gt order) sort
    · exact lt_irrefl _ sort

def labels (n : Nat) : Names := List.range (2*n)

def cross (n : Nat) (e : Edge) : Bool := !((decide (e.1 < n) : Bool) == decide (e.2 < n))

def family (n : Nat) : Wires.Source := (frame (labels n) (cross n),(labels n).map fun v => (2*n+v,v))

theorem family_boundary (n : Nat) : Wires.boundary (family n) = labels n := by
  simp [Wires.boundary,family,List.map_map,Function.comp_def,labels,List.dedup_eq_self,List.nodup_range]

private theorem family_sources (n : Nat) : Wires.locals (family n) = (labels n).map (2*n+·) := by
  simp [Wires.locals,family,List.map_map,Function.comp_def]

theorem family_ready {n : Nat} (positive : 1 ≤ n) : Wires.Ready (family n) := by
  rw [Wires.Ready,family_sources,family_boundary]
  refine ⟨frame_width _ _,List.nodup_range.map (fun _ _ equal => by omega),?_,?_⟩
  · simp only [List.length_map,labels,List.length_range]
    omega
  · intro v used
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    have outside : 2*n+x ∉ labels n := by simp only [labels,List.mem_range]; omega
    exact ⟨fun seen => outside (frame_scope _ _ seen),outside⟩

theorem family_bipartite (n : Nat) : Bipartite (edges ((family n).1,Wires.boundary (family n))) := by
  rw [family_boundary]
  refine ⟨fun v => decide (v < n),?_⟩
  rintro ⟨x,y⟩ used
  have colour := (edges_frame.mp used).2.2.2
  simpa [cross] using colour

private def one (v : Nat) (x : Nat) : Bool := x == v

private theorem singleton_valid (ns : Names) (allowed : Edge → Bool) (x : Nat) :
    (frame ns allowed).eval (one x) = true := by
  apply (frame_exact ns allowed _).mpr
  rintro ⟨u,v⟩ used _ ⟨hu,hv⟩
  have order := (mem_pairs.mp used).2.2
  have same : u = v := (beq_iff_eq.mp hu).trans (beq_iff_eq.mp hv).symm
  exact order.ne same

theorem family_decides {n : Nat} (positive : 1 ≤ n) : Wires.solve (family n) = some true := by
  have good := family_ready positive
  obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp ((Wires.solve_iff (family n)).mpr ⟨good,family_bipartite n⟩)
  have witness : ∃ a,Model (Wires.input (family n)) a := by
    have port : 0 ∈ Wires.boundary (family n) := by rw [family_boundary]; simp only [labels,List.mem_range]; omega
    have nonzero : support (Wires.boundary (family n)) (one 0) ≠ [] := fun no =>
      List.not_mem_nil (no ▸ (mem_support.mpr ⟨port,by simp [one]⟩))
    obtain ⟨a,_,ok⟩ := (Wires.input_projection good (one 0)).mpr ⟨singleton_valid _ _ _,nonzero⟩
    exact ⟨a,ok⟩
  have yes := (Wires.solve_exact found).mpr witness
  simpa only [yes] using found

theorem family_uses_raw_entry {n : Nat} (positive : 1 ≤ n) :
    WireEntry.run (Wires.input (family n)) = some true := by
  rw [WireEntry.run_input (family_ready positive)]
  exact family_decides positive

private def stamp (ns : Names) (a : Nat → Bool) : Pins := ns.map fun v => (v,a v)

theorem family_profiles_unbounded (n : Nat) :
    2*n + 1 ≤ (ProjectedPins.projection (family n).1 (Wires.boundary (family n))).length := by
  rw [family_boundary]
  let ns := labels n
  let word := fun v => stamp ns (one v)
  let zero := stamp ns (fun _ => false)
  let samples := zero :: ns.map word
  have unique : samples.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro used
      obtain ⟨v,hv,same⟩ := List.mem_map.mp used
      have equal := congrArg (fun p => AffineHull.bit p v) same
      simp only [word,zero,stamp,stamp_reads hv,one,beq_self_eq_true,Bool.true_eq_false] at equal
    · apply (show ns.Nodup from List.nodup_range).map_on
      intro v hv w _ same
      have equal := congrArg (fun p => AffineHull.bit p v) same
      simpa only [word,stamp,stamp_reads hv,one,beq_self_eq_true,Bool.true_eq,beq_iff_eq] using equal
  have present : samples ⊆ ProjectedPins.projection (family n).1 ns := by
    intro p used
    apply (ProjectedPins.projection_exact (frame_width _ _) ns p).mpr
    rcases List.mem_cons.mp used with rfl | someWord
    · exact ⟨fun _ => false,(frame_exact _ _ _).mpr (by simp),rfl⟩
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp someWord
      exact ⟨one v,singleton_valid _ _ v,rfl⟩
  simpa only [samples,List.length_cons,List.length_map,ns,labels,List.length_range] using unique.length_le_of_subset present

theorem family_clears_profile_cap {n : Nat} (large : 4 ≤ n) :
    ProjectedPins.run ((family n).1,7) (Wires.boundary (family n)) = none ∧ Wires.solve (family n) = some true := by
  have lower := family_profiles_unbounded n
  have big : ¬ (ProjectedPins.projection (family n).1 (Wires.boundary (family n))).length ≤ 7 := by omega
  refine ⟨?_,family_decides (by omega)⟩
  have thin : ProjectedPins.Binary (family n).1 := frame_width _ _
  rw [ProjectedPins.run_exact thin]
  simp [ProjectedPins.fit,big]

theorem family_recycles_two {n : Nat} (large : 2 ≤ n) : ∃ t,
    Wires.compile (family n) = some t ∧
      (ParityCut.Closure.live t) + 2*n = ParityCut.Closure.live (Wires.input (family n)) + 2 := by
  obtain ⟨t,built⟩ := Option.isSome_iff_exists.mp ((Wires.compile_iff (family n)).mpr
    ⟨family_ready (by omega),family_bipartite n⟩)
  refine ⟨t,built,?_⟩
  simpa only [ParityCut.Closure.live,family_sources,List.length_map,labels,List.length_range] using Wires.compile_live_count built

namespace Controls

private def pentagon : List Edge := [(0,1),(0,4),(1,2),(2,3),(3,4)]
private def allowed (e : Edge) : Bool := pentagon.contains e
private def query : Boundary := (frame (List.range 5) allowed,List.range 5)

theorem same_edges : edges query = pentagon := by decide +kernel

theorem pentagon_declined : partition query = none := by
  have no : TwoSAT.solve (Probe.SharedSeedConsequences.Search.PairCover.coloring pentagon) = false := by decide +kernel
  simp [partition,same_edges,no]

private def tag (v : Nat) : Code := if v = 4 then (true,true) else (decide (v % 2 = 0),decide (v % 2 = 1))

theorem pentagon_three_colours : Colouring query tag := by
  constructor
  · intro v used
    have bound : v < 5 := List.mem_range.mp used
    interval_cases v <;> decide
  · rw [same_edges]
    intro e used
    simp only [pentagon,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide

end Controls
end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour
