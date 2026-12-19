import ResidualColourTerminalPaddingRecover

namespace CanonicalResidual.ColourApexFold.TerminalPadding

open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TwoPortProjection.Discovery (frame component mem_available)

private theorem arc_live {g : Graph} {x y : Nat} (scope : PairQuotient.ScopedEdges g)
    (arc : Merge.Arc g.2 x y) : x ∈ g.1 ∧ y ∈ g.1 := by
  rcases arc with forward | back
  · exact scope (x,y) forward
  · exact (scope (y,x) back).symm

private theorem frame_adjacency_normalize (g : Graph) (e : Edge) {u v : Nat}
    (hu : u ∈ (frame (g,e)).1) (hv : v ∈ (frame (g,e)).1) :
    adjacent (frame (PairQuotient.normalize g,e)) u v = adjacent (frame (g,e)) u v := by
  exact (induced_adjacent (g := PairQuotient.normalize g) hu hv).trans
    ((PairQuotient.normalize_adjacent (g := g) (mem_available.mp hu).1 (mem_available.mp hv).1).trans
      (induced_adjacent (g := g) hu hv).symm)

private theorem frame_arc_normalize (g : Graph) (e : Edge) (u v : Nat) :
    Merge.Arc (frame (PairQuotient.normalize g,e)).2 u v ↔ Merge.Arc (frame (g,e)).2 u v := by
  constructor
  · intro arc
    have scope : PairQuotient.ScopedEdges (frame (PairQuotient.normalize g,e)) :=
      OnePortPeel.induced_scope _ _
    obtain ⟨hu,hv⟩ := arc_live scope arc
    exact adjacent_iff.mp ((frame_adjacency_normalize g e hu hv).symm.trans (adjacent_iff.mpr arc))
  · intro arc
    have scope : PairQuotient.ScopedEdges (frame (g,e)) := OnePortPeel.induced_scope _ _
    obtain ⟨hu,hv⟩ := arc_live scope arc
    exact adjacent_iff.mp ((frame_adjacency_normalize g e hu hv).trans (adjacent_iff.mpr arc))

theorem normalize_component (g : Graph) (e : Edge) (s : Nat) :
    component (frame (PairQuotient.normalize g,e),s) = component (frame (g,e),s) := by
  have equivalence (v : Nat) :
      Merge.Walk (frame (PairQuotient.normalize g,e)).2 s v ↔ Merge.Walk (frame (g,e)).2 s v := by
    constructor
    · intro w
      induction w with
      | refl => exact .refl
      | tail _ edge ih => exact ih.tail ((frame_arc_normalize g e _ _).mp edge)
    · intro w
      induction w with
      | refl => exact .refl
      | tail _ edge ih => exact ih.tail ((frame_arc_normalize g e _ _).mpr edge)
  change ((frame (g,e)).1.filter (Merge.connected (frame (PairQuotient.normalize g,e)).2 s)) =
    ((frame (g,e)).1.filter (Merge.connected (frame (g,e)).2 s))
  apply List.filter_congr
  intro v _
  exact Bool.eq_iff_iff.mpr ((Merge.connected_exact _ _ _).trans
    ((equivalence v).trans (Merge.connected_exact _ _ _).symm))

theorem normalize_parts (g : Graph) (e : Edge) :
    TilePartialScan.parts (frame (PairQuotient.normalize g,e)) = TilePartialScan.parts (frame (g,e)) := by
  change ((frame (g,e)).1.map (fun s => component (frame (PairQuotient.normalize g,e),s))).dedup =
    ((frame (g,e)).1.map (fun s => component (frame (g,e),s))).dedup
  exact congrArg List.dedup (List.map_congr_left (fun s _ => normalize_component g e s))

theorem normalize_no_pair_split (g : Graph) :
    BalancedPort.NoPairSplit (PairQuotient.normalize g) ↔ BalancedPort.NoPairSplit g := by
  constructor
  · intro present e first last apart a ha b hb
    apply present e first last apart a _ b _
    · simpa only [normalize_parts] using ha
    · simpa only [normalize_parts] using hb
  · intro present e first last apart a ha b hb
    rw [normalize_parts] at ha hb
    exact present e first last apart a ha b hb

theorem padded_root_terminal {g : Graph} (distinct : g.1.Nodup) (scope : PairQuotient.ScopedEdges g) :
    BalancedPort.locate (BalancedPort.root (pad g)) = none := by
  have nd := pad_nodup distinct
  have normalized : BalancedPort.root (pad g) = PairQuotient.normalize (pad g) := by
    unfold BalancedPort.root CutFactor.prepare
    rw [nd.dedup,OnePortPeel.induce_self (pad_scoped scope)]
  rw [normalized]
  exact BalancedPort.no_pair_split_terminal nd ((normalize_no_pair_split _).mpr (pad_no_pair_split g))


open ColourDomain.HallPeel (neighbourhood mem_neighbourhood)
open Erase (inspect sameOpen twinClass kept outsideNeighbours check erase)

private theorem neighbourhood_normalize {g : Graph} {h : Nat} (live : h ∈ g.1) :
    neighbourhood (PairQuotient.normalize g) h = neighbourhood g h := by
  have equal : shadows (PairQuotient.normalize g) h = shadows g h :=
    List.filter_congr (fun x hx => PairQuotient.normalize_adjacent live hx)
  simp only [neighbourhood,equal]

private theorem twin_class_normalize {g : Graph} {h : Nat} (live : h ∈ g.1) :
    twinClass (PairQuotient.normalize g) h = twinClass g h := by
  apply List.filter_congr
  intro x visible
  apply Bool.eq_iff_iff.mpr
  rw [Erase.same_open_iff,Erase.same_open_iff]
  constructor
  · intro eq v used
    exact (PairQuotient.normalize_adjacent (g := g) visible used).symm.trans
      ((eq v used).trans (PairQuotient.normalize_adjacent (g := g) live used))
  · intro eq v used
    exact (PairQuotient.normalize_adjacent (g := g) visible used).trans
      ((eq v used).trans (PairQuotient.normalize_adjacent (g := g) live used).symm)

private theorem masks_normalize {g : Graph} {h : Nat} (live : h ∈ g.1) :
    (inspect (PairQuotient.normalize g,h)).2 = (inspect (g,h)).2 :=
  Prod.ext (twin_class_normalize live) (neighbourhood_normalize live)

private theorem kept_normalize {g : Graph} {h : Nat} (live : h ∈ g.1) (x : Nat) :
    kept (inspect (PairQuotient.normalize g,h)) x = kept (inspect (g,h)) x := by
  unfold kept
  rw [masks_normalize live]

theorem check_normalize {g : Graph} {h : Nat} (hLive : h ∈ g.1)
    (good : check (inspect (g,h)) = true) : check (inspect (PairQuotient.normalize g,h)) = true := by
  let p := inspect (g,h)
  let q := inspect (PairQuotient.normalize g,h)
  have equal := masks_normalize hLive
  have sameHub : q.2.1 = p.2.1 := congrArg Prod.fst equal
  have sameBank : q.2.2 = p.2.2 := congrArg Prod.snd equal
  apply List.all_eq_true.mpr
  intro c listed
  have live : c ∈ p.2.2 := sameBank ▸ listed
  have cLive : c ∈ g.1 := (mem_neighbourhood.mp live).1
  obtain ⟨apart,independent,narrow⟩ := Erase.checked_cell good live
  have a : (!q.2.1.contains c) = true := by simpa [sameHub] using apart
  have b : q.2.2.all (fun x => !adjacent (PairQuotient.normalize g) c x) = true := by
    apply List.all_eq_true.mpr
    intro x used
    have xLive : x ∈ p.2.2 := sameBank ▸ used
    have off : adjacent g c x = false := independent x xLive
    rw [PairQuotient.normalize_adjacent cLive (mem_neighbourhood.mp xLive).1,off]
    rfl
  have sameFringe : outsideNeighbours q c = outsideNeighbours p c := by
    change (neighbourhood (PairQuotient.normalize g) c).filter (kept q) = (neighbourhood g c).filter (kept p)
    rw [neighbourhood_normalize cLive]
    exact List.filter_congr (fun x _ => kept_normalize hLive x)
  have c' : (outsideNeighbours q c).length ≤ 1 := by rwa [sameFringe]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,decide_eq_true c'⟩

theorem normalized_pad_recovers {g : Graph} (scope : PairQuotient.ScopedEdges g) :
    ∃ out,Erase.scan (PairQuotient.normalize (pad g)) = some out ∧
      out.1 = oldNames g ∧ (Colourable out 3 ↔ Colourable g 3) := by
  let p := PairQuotient.normalize (pad g)
  let out := erase (inspect (p,0))
  have zeroHub : 0 ∈ hubs := by decide
  have zeroLive : 0 ∈ (pad g).1 := padded_vertices.mpr (.inl zeroHub)
  have good := check_normalize zeroLive (check_padding (g := g) zeroHub)
  have head : Erase.attempt (p,0) = some out := by simp [Erase.attempt,p,out,good]
  have hit : Erase.scan p = some out := by
    change (0::1::2::(bank g ++ oldNames g)).findSome? (fun h => Erase.attempt (p,h)) = _
    simp [head]
  have names : out.1 = (renamed g).1 := by
    change ((pad g).1.filter (kept (inspect (p,0)))) = (renamed g).1
    rw [← erase_padding scope zeroHub]
    exact List.filter_congr (fun x _ => kept_normalize zeroLive x)
  exact ⟨out,hit,names,(Erase.scan_exact hit).trans
    ((PairQuotient.normalize_exact _ 3).trans (pad_exact scope))⟩


theorem normalize_idempotent (g : Graph) :
    PairQuotient.normalize (PairQuotient.normalize g) = PairQuotient.normalize g := by
  change (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent (PairQuotient.normalize g) e.1 e.2)) =
    (g.1,(PairQuotient.pool g.1).filter (fun e => adjacent g e.1 e.2))
  apply congrArg (fun es => (g.1,es))
  apply List.filter_congr
  intro e used
  obtain ⟨first,last,_⟩ := PairQuotient.mem_pool.mp used
  exact PairQuotient.normalize_adjacent first last


end CanonicalResidual.ColourApexFold.TerminalPadding
