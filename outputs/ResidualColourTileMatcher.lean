import ResidualColourTileBlueprint
import ResidualColourTileMask

namespace CanonicalResidual.ColourApexFold.TileMatcher

open TwoPortProjection (Proposal Phase Enclosed rewrite)

def meeting (p : Proposal) : Bool :=
  TwoPortProjection.closedCheck p && (p.2.2.dedup.length == p.2.2.length)

theorem meeting_exact {p : Proposal} : meeting p = true ↔ Enclosed p.1 p.2.1 p.2.2 ∧ p.2.2.Nodup := by
  simp only [meeting,Bool.and_eq_true_iff,TwoPortProjection.closedCheck_exact,beq_iff_eq,List.nodup_iff_length_dedup_eq]

theorem patch_nodup {g : Graph} {p : Edge} {r : List Nat} (closed : Enclosed g p r) (unique : r.Nodup) :
    (TileMask.patch g p r).1.Nodup := by
  change (p.1::p.2::r).Nodup
  exact List.nodup_cons.mpr ⟨by simpa only [List.mem_cons,not_or] using ⟨closed.distinct,closed.primaryOutside⟩,
    List.nodup_cons.mpr ⟨closed.secondaryOutside,unique⟩⟩

def nameAt (hostRows : TileKeys.Keys) (f : TileKeys.Key) : Nat :=
  ((hostRows.find? (fun row => row.2 == f)).getD (0,f)).1

def correspondence (reference hostRows : TileKeys.Keys) : List Edge :=
  reference.map fun row => (row.1,nameAt hostRows row.2)

def decode (mapping : List Edge) (a : Nat) : Nat := TileKeys.lookup 0 mapping a

def equalBy (reference host : Graph) (mapping : List Edge) (a b : Nat) : Bool :=
  adjacent reference a b == adjacent host (decode mapping a) (decode mapping b)

def verify (reference host : Graph) (ports : Edge) (mapping : List Edge) : Bool :=
  let names := reference.1.map (decode mapping)
  ((decode mapping 0 == ports.1 && decode mapping 22 == ports.2) &&
    ((names.dedup.length == names.length) && names.all host.1.contains && host.1.all names.contains)) &&
    reference.1.all fun a => reference.1.all (equalBy reference host mapping a)

theorem verify_sound {reference host : Graph} {p : Edge} {m : List Edge} (refNames : reference.1.Nodup)
    (hostNames : host.1.Nodup) (accepted : verify reference host p m = true) :
    TileKeys.Renames reference host (decode m) ∧ decode m 0 = p.1 ∧ decode m 22 = p.2 := by
  obtain ⟨⟨⟨first,last⟩,⟨⟨unique,into⟩,onto⟩⟩,comparisons⟩ :=
    (show ((decode m 0 = p.1 ∧ decode m 22 = p.2) ∧
        ((((reference.1.map (decode m)).dedup.length = (reference.1.map (decode m)).length) ∧
          (reference.1.map (decode m)).all host.1.contains = true) ∧
          host.1.all (reference.1.map (decode m)).contains = true)) ∧
        (reference.1.all fun a => reference.1.all (equalBy reference host m a)) = true from by
      simpa only [verify,Bool.and_eq_true_iff,beq_iff_eq] using accepted)
  have noRepeat := List.nodup_iff_length_dedup_eq.mpr unique
  refine ⟨⟨?_,(List.nodup_map_iff_inj_on refNames).mp noRepeat,?_⟩,first,last⟩
  · apply (List.perm_ext_iff_of_nodup noRepeat hostNames).mpr
    intro x
    exact ⟨fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp into x hx),
      fun hx => List.contains_iff_mem.mp (List.all_eq_true.mp onto x hx)⟩
  · intro x hx y hy
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp comparisons x hx) y hy)

theorem verify_complete {reference host : Graph} {p : Edge} {m : List Edge}
    (hostNames : host.1.Nodup) (renames : TileKeys.Renames reference host (decode m))
    (first : decode m 0 = p.1) (last : decode m 22 = p.2) : verify reference host p m = true := by
  let names := reference.1.map (decode m)
  have uniq : names.Nodup := renames.names.nodup_iff.mpr hostNames
  have extra : names.all host.1.contains = true := List.all_eq_true.mpr
    (fun x hx => List.contains_iff_mem.mpr (renames.names.mem_iff.mp hx))
  have missing : host.1.all names.contains = true := List.all_eq_true.mpr
    (fun x hx => List.contains_iff_mem.mpr (renames.names.mem_iff.mpr hx))
  have agrees : (reference.1.all fun x => reference.1.all (equalBy reference host m x)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    exact beq_iff_eq.mpr (renames.edges x hx y hy)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr first,beq_iff_eq.mpr last⟩,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (List.nodup_iff_length_dedup_eq.mp uniq),extra⟩,missing⟩⟩,agrees⟩

theorem models_rename {g h : Graph} {move : Nat → Nat} {a b : Nat} {c d : Fin 3}
    (renames : TileKeys.Renames g h move) (aIn : a ∈ g.1) (bIn : b ∈ g.1) :
    (∃ f : Nat → Fin 3,Proper g f ∧ f a = c ∧ f b = d) ↔
      ∃ f : Nat → Fin 3,Proper h f ∧ f (move a) = c ∧ f (move b) = d := by
  classical
  constructor
  · rintro ⟨paint,proper,first,last⟩
    let inverse (x : Nat) := if hit : ∃ z ∈ g.1,move z = x then Classical.choose hit else 0
    have right {x : Nat} (hx : x ∈ h.1) : inverse x ∈ g.1 ∧ move (inverse x) = x := by
      have existsPre : ∃ z ∈ g.1,move z = x := List.mem_map.mp (renames.names.mem_iff.mpr hx)
      simp only [inverse,dite_eq_left existsPre]
      exact Classical.choose_spec existsPre
    have left {x : Nat} (hx : x ∈ g.1) : inverse (move x) = x := by
      have back := right (renames.names.mem_iff.mp (List.mem_map_of_mem hx))
      exact renames.unique _ back.1 x hx back.2
    refine ⟨paint ∘ inverse,?_,?_,?_⟩
    · intro x hx y hy edge
      obtain ⟨a'In,a'Eq⟩ := right hx
      obtain ⟨b'In,b'Eq⟩ := right hy
      apply proper _ a'In _ b'In
      rw [renames.edges _ a'In _ b'In,a'Eq,b'Eq]
      exact edge
    · rw [Function.comp_apply,left aIn,first]
    · rw [Function.comp_apply,left bIn,last]
  · rintro ⟨paint,proper,first,last⟩
    refine ⟨paint ∘ move,?_,first,last⟩
    intro x hx y hy edge
    exact proper _ (renames.names.mem_iff.mp (List.mem_map_of_mem hx))
      _ (renames.names.mem_iff.mp (List.mem_map_of_mem hy)) ((renames.edges x hx y hy).symm.trans edge)

def compatible (host : Graph) (ports : Edge) (hostRows : TileKeys.Keys) (item : Nat × TileKeys.Keys) : Bool :=
  verify (TileBlueprint.graph item.1) host ports (correspondence item.2 hostRows)

def identify (p : Proposal) : Option Nat :=
  if meeting p then
    let host := TileMask.patch p.1 p.2.1 p.2.2
    let measured := TileKeys.keys host p.2.1
    ((TileBlueprint.catalogue.find? (compatible host p.2.1 measured)).map Prod.fst)
  else none

theorem identify_sound {p : Proposal} {hole : Nat} (hit : identify p = some hole) :
    hole < 22 ∧ Enclosed p.1 p.2.1 p.2.2 ∧
      ∀ same,Phase (TileMask.mask p.1 p.2.2) p.2.1 p.2.2 same ↔
        Phase LargeGirthPadding.fragment (0,22) (TileBlueprint.retained hole) same := by
  dsimp only [identify] at hit
  split at hit
  · rename_i accepts
    obtain ⟨closed,unique⟩ := meeting_exact.mp accepts
    let host := TileMask.patch p.1 p.2.1 p.2.2
    let rows := TileKeys.keys host p.2.1
    cases h : TileBlueprint.catalogue.find? (compatible host p.2.1 rows) with
    | none => simp [host,rows,h] at hit
    | some item =>
      have itemHole : item.1 = hole := Option.some.inj (by simpa only [host,rows,h,Option.map_some] using hit)
      have fine := List.find?_some h
      obtain ⟨ren,first,last⟩ := verify_sound (TileBlueprint.graph_nodup item.1) (patch_nodup closed unique) fine
      have used := List.mem_of_find?_eq_some h
      obtain ⟨i,valid,eq⟩ := List.mem_map.mp used
      have index : i < 22 := List.mem_range.mp valid
      have agrees : i = hole := (congrArg Prod.fst eq).trans itemHole
      have witnessed (same : Bool) := models_rename ren (TileBlueprint.first_listed item.1) (TileBlueprint.last_listed item.1)
        (c := 0) (d := TwoPortProjection.phaseColour same)
      simp only [first,last,itemHole] at witnessed
      exact ⟨agrees ▸ index,closed,fun same => (witnessed same).symm⟩
  · contradiction

theorem identify_rewrite_exact {p : Proposal} {hole : Nat} (hit : identify p = some hole) :
    PairQuotient.Feasible (rewrite p.1 p.2.1 p.2.2 (hole != 0) true) ↔ Colourable p.1 3 := by
  obtain ⟨small,closed,phases⟩ := identify_sound hit
  exact TileMask.rewrite_masked_exact closed
    (TileBlueprint.eq_phase small |>.trans (phases true).symm)
    ⟨fun _ => (phases false).mpr (LargeGirthTilePhases.different_for_every_trace _),fun _ => rfl⟩

end CanonicalResidual.ColourApexFold.TileMatcher
