import ResidualColourPairRigidSeparatorDecision
import ResidualColourPaletteQuotient

/-! The incidence graph between movable pieces and fixed nonmember pieces. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest

open Erase (Pattern erase)
open TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def mobile (s : Prepared) : List Nat := outside (s,rigid s)

def mobileGraph (s : Prepared) : Graph := outsideGraph (s,rigid s)

def key (g : Graph) (v : Nat) : Nat := SignedPairs.PaletteQuotient.root g.1 g.2 v

def keys (g : Graph) : List Nat := (g.1.map (key g)).dedup

def zone (g : Graph) (r : Nat) : List Nat := component (g,r)

def directed (e : Edge) : List Edge := [e,(e.2,e.1)]

def joins (s : Prepared) (e : Edge) : Bool := (mobile s).contains e.1 && (rigid s).contains e.2

def joinKeys (s : Prepared) (e : Edge) : Edge := (key (mobileGraph s) e.1,key (rigidGraph s) e.2)

def seams (s : Prepared) : List Edge :=
  ((((joint s.1).2.flatMap directed).filter (joins s)).map (joinKeys s)).dedup

def incident (edges : List Edge) (r : Nat) : List Nat :=
  (edges.filter fun e => e.1 == r).map Prod.snd

def atMobile (s : Prepared) (r : Nat) : List Nat := incident (seams s) r

def patchWith (s : Prepared) (edges : List Edge) (r : Nat) : List Nat :=
  zone (mobileGraph s) r ++ (incident edges r).flatMap (zone (rigidGraph s))

def patch (s : Prepared) (r : Nat) : List Nat := patchWith s (seams s) r

def boardWith (s : Prepared) (edges : List Edge) : List (List Nat) :=
  ((keys (rigidGraph s)).map (zone (rigidGraph s))) ++ ((keys (mobileGraph s)).map (patchWith s edges))

def board (s : Prepared) : List (List Nat) := boardWith s (seams s)

theorem key_live {g : Graph} {v : Nat} (live : v ∈ g.1) : key g v ∈ g.1 :=
  (SignedPairs.PaletteQuotient.root_spec g.2 live).1

theorem key_walk {g : Graph} {v : Nat} (live : v ∈ g.1) : Merge.Walk g.2 v (key g v) :=
  (SignedPairs.PaletteQuotient.root_spec g.2 live).2

theorem listed_key {g : Graph} {v : Nat} (live : v ∈ g.1) : key g v ∈ keys g :=
  List.mem_dedup.mpr (List.mem_map_of_mem live)

theorem listed_key_live {g : Graph} {r : Nat} (used : r ∈ keys g) : r ∈ g.1 := by
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact key_live h

theorem owns {g : Graph} {v : Nat} (live : v ∈ g.1) : v ∈ zone g (key g v) :=
  mem_component.mpr ⟨live,TerminalCut.walk_reverse (key_walk live)⟩

theorem same_key {g : Graph} {u v : Nat} (a : u ∈ g.1) (b : v ∈ g.1)
    (walk : Merge.Walk g.2 u v) : key g u = key g v :=
  (SignedPairs.PaletteQuotient.root_eq_iff g.2 a b).mpr walk

theorem edge_between_keys {g : Graph} {xs : List Nat} {u v : Nat}
    (left : u ∈ xs) (right : v ∈ xs) (edge : (u,v) ∈ g.2) :
    key (induce g xs) u = key (induce g xs) v := by
  have seen : (u,v) ∈ (induce g xs).2 := by simp [induce,left,right,edge]
  exact same_key left right (.single (.inl seen))

theorem mobile_not_rigid {s : Prepared} {v : Nat} (h : v ∈ mobile s) : v ∉ rigid s :=
  (outside_iff.mp h).2

theorem rigid_remaining {s : Prepared} {v : Nat} (h : v ∈ rigid s) : v ∈ remaining s :=
  (List.mem_filter.mp h).1

theorem remaining_cases {s : Prepared} {v : Nat} (h : v ∈ remaining s) :
    v ∈ mobile s ∨ v ∈ rigid s := by
  by_cases rigid : v ∈ rigid s
  · exact .inr rigid
  · exact .inl (outside_iff.mpr ⟨h,rigid⟩)

theorem seams_distinct (s : Prepared) : (seams s).Nodup := List.nodup_dedup _

theorem edge_seam {s : Prepared} {u v : Nat} (a : u ∈ mobile s) (b : v ∈ rigid s)
    (edge : (u,v) ∈ (joint s.1).2 ∨ (v,u) ∈ (joint s.1).2) :
    (key (mobileGraph s) u,key (rigidGraph s) v) ∈ seams s := by
  have found : (u,v) ∈ (joint s.1).2.flatMap directed := by
    rcases edge with e | e
    · exact List.mem_flatMap.mpr ⟨(u,v),e,by simp [directed]⟩
    · exact List.mem_flatMap.mpr ⟨(v,u),e,by simp [directed]⟩
  have record : joins s (u,v) = true :=
    Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr a,List.contains_iff_mem.mpr b⟩
  unfold seams
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(u,v),List.mem_filter.mpr ⟨found,record⟩,rfl⟩)

theorem seam_keys {s : Prepared} {e : Edge} (h : e ∈ seams s) :
    e.1 ∈ keys (mobileGraph s) ∧ e.2 ∈ keys (rigidGraph s) := by
  obtain ⟨uv,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  have used := (List.mem_filter.mp seen).2
  obtain ⟨a,b⟩ : uv.1 ∈ mobile s ∧ uv.2 ∈ rigid s := by simpa [joins] using used
  exact ⟨listed_key a,listed_key b⟩

theorem zone_rigid {s : Prepared} {r v : Nat} (h : v ∈ zone (rigidGraph s) r) : v ∈ rigid s :=
  (mem_component.mp h).1

theorem rigid_false {p : Pattern} {v : Nat} (h : v ∈ rigid (prepare p)) {z : Nat → Bool}
    (fit : (frame p).eval z = true) : z v = false :=
  forced_exact.mp (List.mem_filter.mp h).2 z fit

theorem fixed_zone {p : Pattern} (r : Nat) : Fixed p (zone (rigidGraph (prepare p)) r) := by
  intro v inside z fit
  exact rigid_false (zone_rigid inside) fit

theorem rigid_zone_walk {s : Prepared} {r v : Nat} (live : r ∈ rigid s) (used : v ∈ zone (rigidGraph s) r) :
    Merge.Walk (induce (joint s.1) (zone (rigidGraph s) r)).2 r v := by
  have inCuts : zone (rigidGraph s) r ∈ cuts s :=
    List.mem_dedup.mpr (List.mem_map_of_mem (f := rigidPart s) live)
  obtain ⟨w,path⟩ := cut_connected inCuts
  have start : r ∈ zone (rigidGraph s) r := mem_component.mpr ⟨live,.refl⟩
  exact (TerminalCut.walk_reverse (path r start)).trans (path v used)

theorem mobile_in_patch {s : Prepared} {r v : Nat} (used : v ∈ zone (mobileGraph s) r) :
    v ∈ patch s r := List.mem_append_left _ used

theorem seam_in_patch {s : Prepared} {r t : Nat} (edge : (r,t) ∈ seams s) {v : Nat}
    (used : v ∈ zone (rigidGraph s) t) : v ∈ patch s r := by
  have near : t ∈ atMobile s r := List.mem_map_of_mem (f := Prod.snd)
    (List.mem_filter.mpr ⟨edge,by simp⟩)
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,near,used⟩)

theorem rigid_on_board {s : Prepared} {r : Nat} (live : r ∈ keys (rigidGraph s)) :
    zone (rigidGraph s) r ∈ board s := List.mem_append_left _ (List.mem_map_of_mem live)

theorem mobile_on_board {s : Prepared} {r : Nat} (live : r ∈ keys (mobileGraph s)) :
    patch s r ∈ board s := List.mem_append_right _ (List.mem_map_of_mem live)

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest
