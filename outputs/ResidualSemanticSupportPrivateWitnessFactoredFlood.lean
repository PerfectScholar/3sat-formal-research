import ResidualSemanticSupportPrivateWitnessLargeEntryNative
import ResidualPhaseHullSplitNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows)
open ProjectionWidth
open ProjectionWidth.HullSplit (Piece pieces)

set_option maxHeartbeats 1850000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

def floodNames (f : CNF Nat) (u : Nat) : Names :=
  f.distinctVars.filter (flood f.distinctVars.length f [] u).contains

def floodZones (f : CNF Nat) : List Names := (f.distinctVars.map (floodNames f)).dedup

private theorem cut_same {f : CNF Nat} {part : Names} (closed : Closed f [] part)
    {r : Clause Nat} (hr : r ∈ f) {l m : Literal Nat} (hl : l ∈ r) (hm : m ∈ r) :
    part.contains l.1 = part.contains m.1 := by
  have transfer {a b : Literal Nat} (ha : a ∈ r) (hb : b ∈ r) (inside : a.1 ∈ part) :
      b.1 ∈ part :=
    (closed r (TwoTerminal.mem_local.mpr ⟨hr,a,ha,inside⟩) b hb).resolve_right (by simp)
  exact Bool.eq_iff_iff.mpr ⟨fun h => List.contains_iff_mem.mpr (transfer hl hm (List.contains_iff_mem.mp h)),
    fun h => List.contains_iff_mem.mpr (transfer hm hl (List.contains_iff_mem.mp h))⟩

private theorem cut_model {f : CNF Nat} {part : Names} (closed : Closed f [] part) :
    (Component.links f).eval part.contains = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro row used
  obtain ⟨r,hr,inLink⟩ := List.mem_flatMap.mp used
  cases r with
  | nil => simp [Component.rowLinks] at inLink
  | cons hd tail =>
    obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp inLink
    have model := (Component.equalityRows_eval hd.1 l.1 part.contains).mpr
      (cut_same closed hr (List.mem_cons_self ..) (List.mem_cons_of_mem _ hl))
    exact (CNF.eval_eq_true_iff ..).mp model row h

theorem flood_names_eq {f : CNF Nat} {u : Nat} (seed : u ∈ f.distinctVars) :
    floodNames f u = Component.zone f (Component.links f) u := by
  let n := f.distinctVars.length
  let loc := flood n f [] u
  let zone := Component.zone f (Component.links f) u
  have whole : Closed f [] f.distinctVars := by
    intro r hr lit hl
    exact Or.inl (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,(TwoTerminal.mem_local.mp hr).1,lit.2,hl⟩))
  have validZone : Closed f [] zone := by
    intro r hr lit hl
    obtain ⟨original,other,seen,inside⟩ := TwoTerminal.mem_local.mp hr
    exact Or.inl (Component.zone_holds_row original seen hl inside)
  have capZone : zone.length ≤ n := List.length_filter_le _ _
  have base := flood_bounds (k := n) whole seed seed (Nat.le_refl n)
  have stays := (flood_bounds (k := n) validZone (Component.zone_seed seed) seed capZone).2.1
  have agree (v : Nat) (live : v ∈ f.distinctVars) :
      loc.contains v = Component.linked (Component.links f) u v := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro found
      exact (List.mem_filter.mp (stays (List.contains_iff_mem.mp found))).2
    · intro linked
      have inZone : v ∈ zone := List.mem_filter.mpr ⟨live,linked⟩
      have same := (Component.zone_mem.mp inZone).2 loc.contains (cut_model base.2.2.2)
      exact same ▸ List.contains_iff_mem.mpr base.1
  exact List.filter_congr agree

theorem flood_zones_eq (f : CNF Nat) : floodZones f = Component.zones f := by
  unfold floodZones Component.zones
  exact congrArg List.dedup (List.map_congr_left (fun _ live => flood_names_eq live))

def floodPieces (f : CNF Nat) : List Piece :=
  (floodZones f).map (fun s => (s,localRows f s))

theorem flood_pieces_eq (f : CNF Nat) : floodPieces f = pieces f := by
  unfold floodPieces pieces
  rw [flood_zones_eq]

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N

attribute [local irreducible] flood in
theorem flood_names_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => floodNames p.1 p.2)
    (encPair C N) Ns := by
  let Seed := encPair Ns N
  have data : ComputableInPolyTime (fun p : CNF Nat × Nat => (p.1,([],p.2)))
      (encPair C N) (encPair C Seed) :=
    (fst C N).prod ((const []).prod (snd C N))
  let found := Large.full_flood_poly.comp data
  let context := fst (encPair C Ns) N
  let v := snd (encPair C Ns) N
  let ordered := filterWithInput (test := fun (p : CNF Nat × Names) v => p.2.contains v)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C Ns)) (contains context.snd' v)
  unfold floodNames
  exact ordered.comp ((fst C N).prod found)

attribute [local irreducible] floodNames in
theorem flood_zones_poly : ComputableInPolyTime floodZones C (encList Ns) := by
  unfold floodZones
  exact (AutarkyProfile.dedup_poly Ns).comp
    (mapWithInput (f := floodNames) (CNF.computableInPolyTime_distinctVars N) flood_names_poly)

attribute [local irreducible] floodZones in
theorem flood_pieces_poly : ComputableInPolyTime floodPieces C (encList (encPair Ns C)) := by
  unfold floodPieces
  exact mapWithInput (f := fun f s => (s,localRows f s)) flood_zones_poly
    ((snd C Ns).prod TwoTerminal.localRows_poly)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored
