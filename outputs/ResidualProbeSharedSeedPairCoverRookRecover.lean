import ResidualProbeSharedSeedPairCoverRookRoot
import ResidualProbeSharedSeedPairCoverRookEntry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery

open Cslib.Logic.PL Cslib.Complexity
open TwinQuotient (WeightedQuery weightedWithin)
open RookLayout (Cell FitsLayout labels places conflict conflict_iff)
open CliqueRungs (edgeIn)

def orient (marks : List Nat) (a : Cell) : Cell :=
  if marks.contains a.2.1 then (a.1,(a.2.2,a.2.1)) else a

def colored (g : Edges) (marks : List Nat) : RookLayout.Layout := (root g).map (orient marks)

private theorem orient_label (marks : List Nat) (a : Cell) : (orient marks a).1 = a.1 := by
  simp [orient,apply_ite]

private theorem orient_ports (marks : List Nat) (a : Cell) (u : Nat) :
    InEnds (orient marks a).2 u ↔ InEnds a.2 u := by
  unfold orient
  split <;> simp [InEnds,or_comm]

private theorem orient_colors {marks : List Nat} {a : Cell}
    (h : marks.contains a.2.1 ≠ marks.contains a.2.2) :
    marks.contains (orient marks a).2.1 = false ∧ marks.contains (orient marks a).2.2 = true := by
  cases x : marks.contains a.2.1 <;> cases y : marks.contains a.2.2 <;> simp_all [orient]

private theorem oriented_overlap {marks : List Nat} {a b : Cell}
    (da : marks.contains a.2.1 ≠ marks.contains a.2.2) (db : marks.contains b.2.1 ≠ marks.contains b.2.2) :
    Overlap a.2 b.2 ↔ (orient marks a).2.1 = (orient marks b).2.1 ∨ (orient marks a).2.2 = (orient marks b).2.2 := by
  constructor
  · rintro ⟨u,left,right⟩
    have sidesA := orient_colors da
    have sidesB := orient_colors db
    rcases (orient_ports marks a u).mpr left with rowA | colA <;>
      rcases (orient_ports marks b u).mpr right with rowB | colB
    · exact .inl (rowA.symm.trans rowB)
    · have equal := congrArg marks.contains (rowA.symm.trans colB)
      rw [sidesA.1,sidesB.2] at equal
      contradiction
    · have equal := congrArg marks.contains (colA.symm.trans rowB)
      rw [sidesA.2,sidesB.1] at equal
      contradiction
    · exact .inr (colA.symm.trans colB)
  · rintro (row | col)
    · exact ⟨_,(orient_ports marks a _).mp (.inl rfl),(orient_ports marks b _).mp (.inl row)⟩
    · exact ⟨_,(orient_ports marks a _).mp (.inr rfl),(orient_ports marks b _).mp (.inr col)⟩

private theorem checked_no_loops {g : Edges} {cs : RookLayout.Layout} (cert : RookLayout.check g cs = true) :
    ∀ e ∈ g,e.1 ≠ e.2 := by
  intro e he same
  obtain ⟨a,_,b,_,ha,hb,hit⟩ := RookLayout.checked_input cert he
  exact (conflict_iff.mp hit).1 (ha.trans (same.trans hb.symm))

theorem colored_fits {g : Edges} {marks : List Nat} (found : RootCorrect g)
    (noLoops : ∀ e ∈ g,e.1 ≠ e.2)
    (proper : ∀ e ∈ places (root g),marks.contains e.1 ≠ marks.contains e.2) :
    FitsLayout g (colored g marks) := by
  let cell := fun v => orient marks (v,ends g v)
  have label (v : Nat) : (cell v).1 = v := orient_label marks _
  have mem (v : Nat) (hv : v ∈ vertices g) : cell v ∈ colored g marks := by
    exact List.mem_map.mpr ⟨(v,ends g v),List.mem_map_of_mem hv,rfl⟩
  have paint (v : Nat) (hv : v ∈ vertices g) :
      marks.contains (ends g v).1 ≠ marks.contains (ends g v).2 :=
    proper _ (List.mem_map.mpr ⟨(v,ends g v),List.mem_map_of_mem hv,rfl⟩)
  have exactEdge (v : Nat) (hv : v ∈ vertices g) (w : Nat) (hw : w ∈ vertices g) (apart : v ≠ w) :
      conflict (cell v) (cell w) = true ↔ edgeIn g (v,w) = true := by
    have sides := oriented_overlap (a := (v,ends g v)) (b := (w,ends g w)) (paint v hv) (paint w hw)
    rw [conflict_iff,label,label,and_iff_right apart,← sides]
    exact found.sharing v hv w hw apart
  have shape : colored g marks = (vertices g).map cell := by rw [colored,root,List.map_map]; rfl
  have distinct : (vertices g).Nodup := List.nodup_dedup _
  refine ⟨?_,?_,?_,?_⟩
  · simpa [shape,labels,List.map_map,Function.comp_def,label] using distinct
  · rw [shape,places,List.map_map]
    apply distinct.map_on
    intro v hv w hw equal
    change (cell v).2 = (cell w).2 at equal
    by_contra apart
    apply found.single v hv w hw apart
    have lift (u : Nat) (hu : InEnds (ends g v) u) : InEnds (ends g w) u := by
      apply (orient_ports marks (w,ends g w) u).mp
      change InEnds (cell w).2 u
      rw [← equal]
      exact (orient_ports marks (v,ends g v) u).mpr hu
    exact ⟨lift _ (.inl rfl),lift _ (.inr rfl)⟩
  · intro e he
    have l := vertices_iff.mpr ⟨e,he,.inl rfl⟩
    have r := vertices_iff.mpr ⟨e,he,.inr rfl⟩
    exact ⟨cell e.1,mem _ l,cell e.2,mem _ r,label _,label _,
      (exactEdge _ l _ r (noLoops e he)).mpr (by simpa [edgeIn] using Or.inl he : edgeIn g (e.1,e.2) = true)⟩
  · intro a ha b hb hit
    rw [shape] at ha hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    rw [label,label]
    have apart : v ≠ w := by simpa only [label] using (conflict_iff.mp hit).1
    simpa [edgeIn] using (exactEdge _ hv _ hw apart).mp hit

def paintOf (es : Edges) : List Nat := (PairCover.layout es).2.2

def recover (g : Edges) : Option RookLayout.Layout :=
  let cs := root g
  let es := places cs
  if TwoSAT.solve (coloring es) then some (cs.map (orient (paintOf es))) else none

theorem recover_available {g : Edges} {cs : RookLayout.Layout} (fits : FitsLayout g cs) :
    ∃ new, recover g = some new ∧ FitsLayout g new := by
  have cert := RookLayout.dense_check fits
  have rootOk := root_correct cert
  have colorOk := (recognizes_bipartite _).mpr rootOk.bipartite
  refine ⟨colored g (paintOf (places (root g))),by simp [recover,colored,colorOk],?_⟩
  exact colored_fits rootOk (checked_no_loops cert) (layout_colors colorOk)

def solve (q : WeightedQuery) : Option Bool := (recover q.1.1).bind (RookLayout.solve q)

theorem solve_exact {q : WeightedQuery} {b : Bool} (answer : solve q = some b) :
    b = true ↔ weightedWithin q := by
  match h : recover q.1.1 with
  | none => simp [solve,h] at answer
  | some cs => exact RookLayout.solve_exact (by simpa [solve,h] using answer)

theorem solve_recognizes (q : WeightedQuery) :
    (solve q).isSome = true ↔ ∃ cs, FitsLayout q.1.1 cs := by
  constructor
  · intro available
    cases h : recover q.1.1 with
    | none => simp [solve,h] at available
    | some cs =>
      have cert : RookLayout.check q.1.1 (RookLayout.dense cs) = true := by
        by_contra absent
        have missed := Bool.eq_false_iff.mpr absent
        simp [solve,h,RookLayout.solve,RookLayout.decideDense,missed] at available
      have good := RookLayout.check_good cert
      exact ⟨RookLayout.dense cs,good.1,good.2.1,
        fun _ he => RookLayout.checked_input cert he,
        fun _ ha _ hb yes => RookLayout.checked_conflict cert ha hb yes⟩
  · rintro ⟨cs,fits⟩
    obtain ⟨new,recovered,valid⟩ := recover_available fits
    simpa [solve,recovered] using RookLayout.solve_available valid

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookRecovery
