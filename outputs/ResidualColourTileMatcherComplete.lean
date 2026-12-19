import ResidualColourTileMatcher
import ResidualColourTileKeyCertificate

namespace CanonicalResidual.ColourApexFold.TileMatcher

private def fingerprint (g : Graph) (ports : Edge) (x : Nat) : TileKeys.Key :=
  let two := TileKeys.twice g (TileKeys.seed g ports)
  TileKeys.keyValue g two (TileKeys.twice g two) x

private theorem lookup_fingerprint {g : Graph} {ports : Edge} {x : Nat} (used : x ∈ g.1) :
    TileKeys.lookup (TileKeys.zero,0) (TileKeys.keys g ports) x = fingerprint g ports x :=
  TileKeys.lookup_map _ _ used

private theorem reconstructs {hole : Nat} (small : hole < 22) {host : Graph} {ports : Edge}
    {move : Nat → Nat} (relabel : TileKeys.Renames (TileBlueprint.graph hole) host move)
    (first : move 0 = ports.1) (last : move 22 = ports.2) {x : Nat} (used : x ∈ (TileBlueprint.graph hole).1) :
    decode (correspondence (TileBlueprint.tags hole) (TileKeys.keys host ports)) x = move x := by
  let g := TileBlueprint.graph hole
  let keys := TileKeys.keys host ports
  let k := fingerprint g (0,22) x
  have pins : (move 0,move 22) = ports := Prod.ext first last
  have aligned := TileKeys.keys_rename relabel (ports := (0,22))
    (TileBlueprint.first_listed hole) (TileBlueprint.last_listed hole)
  change ∀ x ∈ g.1,TileKeys.lookup _ _ x = TileKeys.lookup _ (TileKeys.keys host (move 0,move 22)) (move x) at aligned
  rw [pins] at aligned
  have mapped {z : Nat} (hz : z ∈ g.1) : move z ∈ host.1 :=
    relabel.names.mem_iff.mp (List.mem_map_of_mem hz)
  have same (z : Nat) (hz : z ∈ g.1) : fingerprint g (0,22) z = fingerprint host ports (move z) :=
    (lookup_fingerprint hz).symm.trans ((aligned z hz).trans (lookup_fingerprint (mapped hz)))
  have separates : (g.1.map (fingerprint g (0,22))).Nodup := by
    have checked := TileBlueprint.tags_unique small TileBlueprint.catalogue_separates
    change ((g.1.map (fun x => (x,fingerprint g (0,22) x))).map Prod.snd).Nodup at checked
    simpa only [List.map_map,Function.comp_def] using checked
  have present : (move x,k) ∈ keys :=
    List.mem_map.mpr ⟨move x,mapped used,Prod.ext rfl (same x used).symm⟩
  have found : nameAt keys k = move x := by
    unfold nameAt
    cases h : keys.find? (fun row => row.2 == k) with
    | none => exact ((List.find?_eq_none.mp h (move x,k) present) (by simp)).elim
    | some row =>
      have checked : (row.2 == k) = true := List.find?_some (p := fun r : Nat × TileKeys.Key => r.2 == k) h
      have value : row.2 = k := beq_iff_eq.mp checked
      obtain ⟨y,yIn,rowEq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h :
        row ∈ host.1.map (fun y => (y,fingerprint host ports y)))
      obtain ⟨z,zIn,moves⟩ := List.mem_map.mp (relabel.names.mem_iff.mpr yIn)
      have matchesKey : fingerprint g (0,22) z = fingerprint g (0,22) x := by
        rw [same z zIn,moves]
        exact (congrArg Prod.snd rowEq).trans value
      have equal : z = x := (List.nodup_map_iff_inj_on (TileBlueprint.graph_nodup hole)).mp separates z zIn x used matchesKey
      have yEq : y = move x := (moves.symm.trans (congrArg move equal))
      exact (congrArg Prod.fst rowEq).symm.trans yEq
  unfold decode correspondence
  change TileKeys.lookup 0 ((g.1.map (fun x => (x,fingerprint g (0,22) x))).map
    (fun row => (row.1,nameAt keys row.2))) x = move x
  rw [List.map_map]
  exact (TileKeys.lookup_map 0 _ used).trans found

theorem identify_complete {p : TwoPortProjection.Proposal} {hole : Nat} {move : Nat → Nat}
    (small : hole < 22) (ready : meeting p = true)
    (relabel : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch p.1 p.2.1 p.2.2) move)
    (first : move 0 = p.2.1.1) (last : move 22 = p.2.1.2) :
    ∃ found,identify p = some found := by
  let reference := TileBlueprint.graph hole
  let host := TileMask.patch p.1 p.2.1 p.2.2
  let rows := TileKeys.keys host p.2.1
  let m := correspondence (TileBlueprint.tags hole) rows
  have agrees : ∀ x ∈ reference.1,decode m x = move x :=
    fun _ used => reconstructs small relabel first last used
  have verifies : TileKeys.Renames reference host (decode m) := by
    refine ⟨?_,?_,?_⟩
    · rw [List.map_congr_left agrees]
      exact relabel.names
    · intro x hx y hy equal
      exact relabel.unique x hx y hy ((agrees x hx).symm.trans (equal.trans (agrees y hy)))
    · intro x hx y hy
      rw [agrees x hx,agrees y hy]
      exact relabel.edges x hx y hy
  obtain ⟨closed,unique⟩ := meeting_exact.mp ready
  have found : compatible host p.2.1 rows (hole,TileBlueprint.tags hole) = true :=
    verify_complete (patch_nodup closed unique) verifies
      ((agrees _ (TileBlueprint.first_listed hole)).trans first)
      ((agrees _ (TileBlueprint.last_listed hole)).trans last)
  have listed : (hole,TileBlueprint.tags hole) ∈ TileBlueprint.catalogue :=
    List.mem_map_of_mem (f := fun h => (h,TileBlueprint.tags h)) (List.mem_range.mpr small)
  rw [identify,ite_eq_left ready]
  change ∃ found, ((TileBlueprint.catalogue.find? (compatible host p.2.1 rows)).map Prod.fst) = some found
  cases tested : TileBlueprint.catalogue.find? (compatible host p.2.1 rows) with
  | none => exact ((List.find?_eq_none.mp tested _ listed) found).elim
  | some item => exact ⟨item.1,rfl⟩

end CanonicalResidual.ColourApexFold.TileMatcher
