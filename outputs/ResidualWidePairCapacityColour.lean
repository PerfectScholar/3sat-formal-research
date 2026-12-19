import ResidualWidePairCapacity
import ResidualAffineBoundarySyndromeGuardPathChoiceColourRawFixed

/-! The path graph for the existing three-colour encoding exposes exactly the
same compatibility on every pass. -/
namespace CanonicalResidual.WidePairSupport.Capacity.ColourImages

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
  (raw rows row lit pins_pair binary_live site_for_name site_name)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key key_eq exterior outside_thin)
open ColourApexFold (Graph adjacent adjacent_iff adjacent_symm ShortCycleFree)
open ColourApexFold.SquareParityPadding (Loopless)
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Family letters matrix pairs pair_mem compatible_exact letters_mem)
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1850000
set_option maxRecDepth 17000

abbrev seed (g : Graph) : Family := (prepare (raw g)).2.2

theorem binary_parts (g : Graph) : base (raw g) = exterior g ∧ wideRows (raw g) = rows g := by
  have width := PhaseJoin.GuardPathProjection.ChoiceColourFrame.rows_width g
  constructor
  · change ((exterior g ++ rows g).filter fun r => decide (r.length ≤ 2)) = exterior g
    rw [List.filter_append,List.filter_eq_self.mpr (fun r hr => decide_eq_true (outside_thin g r hr)),
      List.filter_eq_nil_iff.mpr (fun r hr => by simp [width r hr]),List.append_nil]
  · change ((exterior g ++ rows g).filter fun r => decide (2 < r.length)) = rows g
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun r hr => by simp [outside_thin g r hr]),
      List.filter_eq_self.mpr (fun r hr => by simp [width r hr]),List.nil_append]

theorem seed_alive (g : Graph) : (prepare (raw g)).1 = false := by
  change (GuardImplicationTable.build (base (raw g))).1 = false
  rw [(binary_parts g).1]
  simpa [ProjectedPins.Shared.check] using binary_live g

theorem lit_mem_row (u : Nat) (c : Color) : lit u c ∈ row u :=
  List.mem_map_of_mem (List.mem_finRange c)

theorem row_mem {g : Graph} {u : Nat} (hu : u ∈ g.1) : row u ∈ rows g :=
  List.mem_map_of_mem (List.mem_dedup.mpr hu)

theorem alphabet_colour {g : Graph} {l : Literal Nat} :
    l ∈ (prepare (raw g)).2.1.2 ↔ ∃ u ∈ g.1,∃ c : Color,l = lit u c := by
  change l ∈ letters (wideRows (raw g)) ↔ _
  rw [(binary_parts g).2,letters_mem]
  constructor
  · rintro ⟨r,hr,used⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp used
    exact ⟨u,List.mem_dedup.mp hu,c,rfl⟩
  · rintro ⟨u,hu,c,rfl⟩
    exact ⟨row u,row_mem hu,lit_mem_row u c⟩

private theorem no_loop {g : Graph} (free : Loopless g) (u : Nat) : adjacent g u u = false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  rcases adjacent_iff.mp edge with same | same <;> exact free _ same rfl

theorem seed_edge {g : Graph} (free : Loopless g) {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1)
    (c d : Color) : (lit u c,lit v d) ∈ seed g ↔ adjacent g u v = false ∨ c ≠ d := by
  let o := GuardImplicationTable.build (exterior g)
  have no : o.1 = false := by
    have := seed_alive g
    simpa only [prepare,(binary_parts g).1] using this
  have hs : lit u c ∈ letters (rows g) := letters_mem.mpr ⟨row u,row_mem hu,lit_mem_row u c⟩
  have ht : lit v d ∈ letters (rows g) := letters_mem.mpr ⟨row v,row_mem hv,lit_mem_row v d⟩
  have form : seed g = pairs (matrix o (letters (rows g))) (letters (rows g)) (letters (rows g)) := by
    simp only [seed,prepare,(binary_parts g).1,(binary_parts g).2]
    change (if o.1 then [] else _) = _
    exact ite_eq_right (by simp [no])
  rw [form,pair_mem]
  change (lit u c ∈ letters (rows g) ∧ lit v d ∈ letters (rows g) ∧
    TwoWideBinaryClosure.Cached.compatible (matrix o (letters (rows g))) (lit u c) (lit v d) = true) ↔ _
  rw [compatible_exact hs ht]
  have left := (pins_pair free u u c c).mpr (Or.inl (no_loop free u))
  have right := (pins_pair free v v d d).mpr (Or.inl (no_loop free v))
  have self : ProjectedPins.Shared.compatible o (lit u c) (lit u c) = true := by
    have pairs := (Bool.and_eq_true_iff.mp left).2
    exact List.all_eq_true.mp (List.all_eq_true.mp pairs _ (by simp)) _ (by simp)
  have liveRight : ProjectedPins.viable (exterior g) [lit v d] = true := by
    rw [← ProjectedPins.Shared.pairwise_extend (outside_thin g)]
    simpa [ProjectedPins.Shared.check] using right
  constructor
  · rintro ⟨_,_,cross⟩
    have extended : ProjectedPins.Shared.extend o (lit u c) [lit v d] = true := by
      simp [ProjectedPins.Shared.extend,self,cross]
    change ProjectedPins.Shared.extend (GuardImplicationTable.build (exterior g)) (lit u c) [lit v d] = true at extended
    rw [ProjectedPins.Shared.extend_exact (outside_thin g) liveRight,
      ← ProjectedPins.Shared.pairwise_extend (outside_thin g)] at extended
    exact (pins_pair free u v c d).mp extended
  · intro ok
    have fit := (Bool.and_eq_true_iff.mp ((pins_pair free u v c d).mpr ok)).2
    exact ⟨hs,ht,List.all_eq_true.mp (List.all_eq_true.mp fit _ (by simp)) _ (by simp)⟩

private theorem seed_incident {g : Graph} {l r : Literal Nat} (hit : (l,r) ∈ seed g) :
    l ∈ (prepare (raw g)).2.1.2 ∧ r ∈ (prepare (raw g)).2.1.2 := by
  change (l,r) ∈ (if (prepare (raw g)).1 then [] else pairs
    (matrix (GuardImplicationTable.build (base (raw g))) (prepare (raw g)).2.1.2)
    (prepare (raw g)).2.1.2 (prepare (raw g)).2.1.2) at hit
  rw [seed_alive,ite_eq_right Bool.false_ne_true] at hit
  exact ⟨(pair_mem.mp hit).1,(pair_mem.mp hit).2.1⟩

private theorem spare : ∀ c d : Color,∃ e : Color,c ≠ e ∧ d ≠ e := by decide +kernel

theorem step_keeps_seed {g : Graph} (free : Loopless g) :
    step (prepare (raw g)).2.1 (seed g) = seed g := by
  unfold step
  apply List.filter_eq_self.mpr
  rintro ⟨l,r⟩ hit
  have ⟨hl,hr⟩ := seed_incident hit
  have keep : (l,r) ∈ step (prepare (raw g)).2.1 (seed g) := by
    apply (step_mem hl hr).mpr
    refine ⟨hit,?_⟩
    obtain ⟨u,hu,c,rfl⟩ := alphabet_colour.mp hl
    obtain ⟨v,hv,d,rfl⟩ := alphabet_colour.mp hr
    intro clause used
    change clause ∈ wideRows (raw g) at used
    rw [(binary_parts g).2] at used
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
    obtain ⟨e,ce,de⟩ := spare c d
    exact ⟨lit w e,lit_mem_row w e,(seed_edge free hu (List.mem_dedup.mp hw) c e).mpr (.inr ce),
      (seed_edge free hv (List.mem_dedup.mp hw) d e).mpr (.inr de)⟩
  exact (List.mem_filter.mp keep).2

private theorem close_eq_of_step {p : Context} {g : Family} (stable : step p g = g) : close p g = g := by
  unfold close
  generalize g.length = bound
  induction bound with
  | zero => rfl
  | succ k ih =>
    have eq : run p g (k+1) = tick p (run p g k) := Function.iterate_succ_apply' ..
    rw [eq]
    cases h : (run p g k).1 <;> simp [tick,h,ih,stable]

theorem closed_eq_seed {g : Graph} (free : Loopless g) :
    close (prepare (raw g)).2.1 (seed g) = seed g :=
  close_eq_of_step (step_keeps_seed free)

theorem misses_false {g : Graph} (free : Loopless g) : misses (rows g) (seed g) = false := by
  apply Bool.eq_false_iff.mpr
  intro no
  obtain ⟨r,hr,s,hs,absent⟩ := misses_mem.mp no
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
  exact absent (lit u 0) (lit_mem_row u 0) (lit v 1) (lit_mem_row v 1)
    ((seed_edge free (List.mem_dedup.mp hu) (List.mem_dedup.mp hv) 0 1).mpr (.inr (by decide)))

theorem rows_survive {g : Graph} (free : Loopless g) : liveRows (rows g) (seed g) = rows g := by
  change (rows g).map (fun r => r.filter fun l => (seed g).contains (l,l)) = _
  conv_rhs => rw [← List.map_id (rows g)]
  apply List.map_congr_left
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  apply List.filter_eq_self.mpr
  intro l hl
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
  exact List.contains_iff_mem.mpr ((seed_edge free (List.mem_dedup.mp hu) (List.mem_dedup.mp hu) c c).mpr
    (.inl (no_loop free u)))

end CanonicalResidual.WidePairSupport.Capacity.ColourImages
