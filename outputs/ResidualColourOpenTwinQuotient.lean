import ResidualColourSignedTwinsNative

namespace CanonicalResidual.ColourApexFold.OpenTwinQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TerminalPadding.PairBank.Choice

set_option maxHeartbeats 1250000

def representative (g : Graph) (v : Nat) : Nat := SignedTwin.rep (g,[]) v

def representatives (g : Graph) : List Edge := g.1.map (fun v => (v,representative g v))

/-- Use the empty equality layer to identify vertices with the same open neighborhood. -/
def collapse (g : Graph) : Graph :=
  let out := SignedTwin.emit (g,representatives g)
  (out.1.dedup,out.2.dedup)

theorem representative_spec {g : Graph} {v : Nat} (live : v ∈ g.1) :
    representative g v ∈ g.1 ∧ ∀ w ∈ g.1,adjacent g (representative g v) w = adjacent g v w := by
  have valid := SignedTwin.rep_valid (b := (g,[])) live
  exact ⟨valid.1,fun w hw => ((SignedTwin.same_exact ..).mp valid.2 w hw).1⟩

theorem representatives_equal_iff {g : Graph} {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) :
    representative g u = representative g v ↔ ∀ w ∈ g.1,adjacent g u w = adjacent g v w := by
  constructor
  · intro eq w hw
    rw [← (representative_spec hu).2 w hw,← (representative_spec hv).2 w hw,eq]
  · intro same
    unfold representative
    rw [SignedTwin.rep_inside (b := (g,[])) hu,SignedTwin.rep_inside (b := (g,[])) hv]
    have tests (z : Nat) : SignedTwin.same (g,[]) z u = SignedTwin.same (g,[]) z v := by
      apply Bool.eq_iff_iff.mpr
      rw [SignedTwin.same_exact,SignedTwin.same_exact]
      refine ⟨fun h w hw => ?_,fun h w hw => ?_⟩
      · exact ⟨(h w hw).1.trans (same w hw),by simp [SignedTwin.equality,adjacent]⟩
      · exact ⟨(h w hw).1.trans (same w hw).symm,by simp [SignedTwin.equality,adjacent]⟩
    unfold SignedTwin.matchName
    rw [show (fun z => SignedTwin.same (g,[]) z u) = (fun z => SignedTwin.same (g,[]) z v) from funext tests]
    obtain ⟨r,found⟩ := SignedTwin.match_exists (b := (g,[])) hv
    change (SignedTwin.matchName (g,[]) v).getD u = (SignedTwin.matchName (g,[]) v).getD v
    rw [found]
    rfl

theorem representative_idem (g : Graph) (v : Nat) : representative g (representative g v) = representative g v :=
  SignedTwin.rep_fixed (g,[]) v

private theorem lookup_representative {g : Graph} {v : Nat} (live : v ∈ g.1) :
    SignedTwin.lookup (representatives g) v = representative g v := by
  exact TileKeys.lookup_map v _ live

theorem collapsed_vertices {g : Graph} {v : Nat} : v ∈ (collapse g).1 ↔ v ∈ g.1 ∧ representative g v = v := by
  change v ∈ (g.1.filter (SignedTwin.stableName (representatives g))).dedup ↔ _
  rw [List.mem_dedup,List.mem_filter]
  exact ⟨fun ⟨hv,h⟩ => ⟨hv,by simpa [SignedTwin.stableName,lookup_representative hv] using h⟩,
    fun ⟨hv,h⟩ => ⟨hv,by simp [SignedTwin.stableName,lookup_representative hv,h]⟩⟩

theorem collapsed_edges {g : Graph} (hScope : PairQuotient.ScopedEdges g) :
    (collapse g).2 = (g.2.map (fun e => (representative g e.1,representative g e.2))).dedup := by
  change (g.2.map (fun e => (SignedTwin.lookup (representatives g) e.1,
    SignedTwin.lookup (representatives g) e.2))).dedup = _
  apply congrArg List.dedup
  apply List.map_congr_left
  intro e he
  obtain ⟨u,v⟩ := hScope e he
  rw [lookup_representative u,lookup_representative v]

theorem representative_survives {g : Graph} {v : Nat} (live : v ∈ g.1) : representative g v ∈ (collapse g).1 :=
  collapsed_vertices.mpr ⟨(representative_spec live).1,representative_idem g v⟩

theorem collapse_scoped {g : Graph} (hScope : PairQuotient.ScopedEdges g) : PairQuotient.ScopedEdges (collapse g) := by
  intro e he
  rw [collapsed_edges hScope] at he
  obtain ⟨before,h,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp he)
  obtain ⟨u,v⟩ := hScope before h
  exact ⟨representative_survives u,representative_survives v⟩

theorem collapse_adjacency {g : Graph} (hScope : PairQuotient.ScopedEdges g) {u v : Nat}
    (hu : u ∈ (collapse g).1) (hv : v ∈ (collapse g).1) : adjacent (collapse g) u v = adjacent g u v := by
  have placed {a b : Nat} (edge : (a,b) ∈ (collapse g).2) : adjacent g a b = true := by
    rw [collapsed_edges hScope] at edge
    obtain ⟨e,he,encoded⟩ := List.mem_map.mp (List.mem_dedup.mp edge)
    obtain ⟨left,right⟩ := hScope e he
    obtain ⟨first,second⟩ := Prod.mk.inj encoded
    have same : adjacent g (representative g e.1) (representative g e.2) = adjacent g e.1 e.2 :=
      SignedTwin.rep_odd (b := (g,[])) left right
    rw [← first,← second,same]
    exact adjacent_iff.mpr (Or.inl he)
  have before {a b : Nat} (ha : a ∈ (collapse g).1) (hb : b ∈ (collapse g).1)
      (edge : (a,b) ∈ g.2) : (a,b) ∈ (collapse g).2 := by
    rw [collapsed_edges hScope]
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨(a,b),edge,Prod.ext (collapsed_vertices.mp ha).2 (collapsed_vertices.mp hb).2⟩
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with a | b
    · exact placed a
    · exact (adjacent_symm g u v).trans (placed b)
  · intro edge
    exact adjacent_iff.mpr ((adjacent_iff.mp edge).imp (before hu hv) (before hv hu))

theorem representatives_adjacency {g : Graph} (hScope : PairQuotient.ScopedEdges g) {u v : Nat}
    (hu : u ∈ g.1) (hv : v ∈ g.1) :
    adjacent (collapse g) (representative g u) (representative g v) = adjacent g u v :=
  (collapse_adjacency hScope (representative_survives hu) (representative_survives hv)).trans
    (SignedTwin.rep_odd (b := (g,[])) hu hv)

theorem collapse_exact {g : Graph} (hScope : PairQuotient.ScopedEdges g) (k : Nat) :
    Colourable (collapse g) k ↔ Colourable g k := by
  constructor
  · rintro ⟨paint,proper⟩
    exact ⟨paint ∘ representative g,fun u hu v hv h =>
      proper _ (representative_survives hu) _ (representative_survives hv) ((representatives_adjacency hScope hu hv).trans h)⟩
  · rintro ⟨paint,proper⟩
    exact ⟨paint,fun u hu v hv h => proper u (collapsed_vertices.mp hu).1 v (collapsed_vertices.mp hv).1
      ((collapse_adjacency hScope hu hv).symm.trans h)⟩

theorem collapse_has_distinct_neighbourhoods {g : Graph} (hScope : PairQuotient.ScopedEdges g) {u v : Nat}
    (hu : u ∈ (collapse g).1) (hv : v ∈ (collapse g).1)
    (same : ∀ w ∈ (collapse g).1,adjacent (collapse g) u w = adjacent (collapse g) v w) : u = v := by
  obtain ⟨oldU,fixU⟩ := collapsed_vertices.mp hu
  obtain ⟨oldV,fixV⟩ := collapsed_vertices.mp hv
  have before (w : Nat) (hw : w ∈ g.1) : adjacent g u w = adjacent g v w := by
    have a := representatives_adjacency hScope oldU hw
    have b := representatives_adjacency hScope oldV hw
    rw [fixU] at a
    rw [fixV] at b
    exact a.symm.trans ((same _ (representative_survives hw)).trans b)
  exact fixU.symm.trans (((representatives_equal_iff oldU oldV).mpr before).trans fixV)

theorem collapse_idempotent {g : Graph} (hScope : PairQuotient.ScopedEdges g) : collapse (collapse g) = collapse g := by
  let out := collapse g
  have stable (v : Nat) (live : v ∈ out.1) : representative out v = v :=
    collapse_has_distinct_neighbourhoods hScope (representative_spec live).1 live (representative_spec live).2
  apply Prod.ext
  · change ((out.1.filter (SignedTwin.stableName (representatives out))).dedup) = out.1
    have all : out.1.filter (SignedTwin.stableName (representatives out)) = out.1 := by
      apply List.filter_eq_self.mpr
      intro v hv
      simp [SignedTwin.stableName,lookup_representative hv,stable v hv]
    rw [all]
    exact (List.nodup_dedup _).dedup
  · rw [collapsed_edges (collapse_scoped hScope)]
    have all : out.2.map (fun e => (representative out e.1,representative out e.2)) = out.2.map id := by
      apply List.map_congr_left
      intro e he
      obtain ⟨a,b⟩ := collapse_scoped hScope e he
      exact Prod.ext (stable e.1 a) (stable e.2 b)
    rw [all,List.map_id]
    exact (List.nodup_dedup _).dedup

private abbrev N := TerminalPadding.encName
private abbrev G := TerminalPadding.encNetwork
private abbrev E := TerminalPadding.encEdge
private abbrev Es := TerminalPadding.encEdges
private abbrev V := TerminalPadding.encNames

theorem representatives_poly : ComputableInPolyTime representatives G Es := by
  let init : ComputableInPolyTime (fun g : Graph => (g,([] : List Edge))) G (encPair G Es) :=
    (id' (encIn := G)).prod (const (encOut := Es) [])
  let v := snd (encPair G Es) N
  let tag := SignedTwin.rep_poly.comp ((fst (encPair G Es) N).prod v)
  exact (mapWithInput (f := fun (b : SignedTwin.Boundary) x => (x,SignedTwin.rep b x))
    (fst G Es).fst' (v.prod tag)).comp init

theorem collapse_poly : ComputableInPolyTime collapse G G := by
  let H := (id' (encIn := G)).prod representatives_poly
  let unique := ((AutarkyProfile.dedup_poly N).comp (fst V Es)).prod ((AutarkyProfile.dedup_poly E).comp (snd V Es))
  exact unique.comp (SignedTwin.emit_poly.comp H)

end CanonicalResidual.ColourApexFold.OpenTwinQuotient
