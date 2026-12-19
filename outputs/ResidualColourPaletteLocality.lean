import ResidualColourPaletteWheel
import ResidualColourPaletteFlags

namespace CanonicalResidual.ColourApexFold.SignedPairs.PaletteLocality

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

abbrev BitView := Edge → Bool
abbrev Rule := BitView → Prop

def fromPalette (m : Palette) : BitView := fun e => m e.1 == m e.2

def UsesOnly (r : Rule) (reads : List Edge) : Prop :=
  ∀ a b, (∀ e ∈ reads,a e = b e) → (r a ↔ r b)

def SoundForPalettes (r : Rule) : Prop := ∀ m,r (fromPalette m)

theorem rejecting_reads_every_wheel_edge {n : Nat} {reads : List Edge} {r : Rule}
    (actual : reads ⊆ (PaletteWheel.wheel n).2) (locality : UsesOnly r reads) (sound : SoundForPalettes r)
    (rejects : ¬ r (fun _ => false)) :
    (PaletteWheel.wheel n).2 ⊆ reads := by
  intro e present
  by_contra missing
  obtain ⟨m,proper⟩ := PaletteWheel.colour_without_edge present
  have agree : ∀ v ∈ reads,fromPalette m v = false := by
    intro v queried
    change (m v.1 == m v.2) = false
    apply Bool.eq_false_iff.mpr
    intro h
    exact proper v (actual queried) (fun eq => missing (eq ▸ queried)) (beq_iff_eq.mp h)
  exact rejects ((locality _ _ agree).mp (sound m))

theorem minimum_wheel_support {n : Nat} {reads : List Edge} {r : Rule}
    (actual : reads ⊆ (PaletteWheel.wheel n).2) (locality : UsesOnly r reads) (sound : SoundForPalettes r)
    (rejects : ¬ r (fun _ => false)) :
    2 * PaletteWheel.rimSize n ≤ reads.length := by
  rw [← PaletteWheel.wheel_length n]
  exact List.Nodup.length_le_of_subset (PaletteWheel.wheel_edges_nodup n)
    (rejecting_reads_every_wheel_edge actual locality sound rejects)

theorem short_wheel_rules_accept {n : Nat} {reads : List Edge} {r : Rule}
    (actual : reads ⊆ (PaletteWheel.wheel n).2) (short : reads.length < 2 * PaletteWheel.rimSize n)
    (locality : UsesOnly r reads) (sound : SoundForPalettes r) : r (fun _ => false) := by
  by_contra rejects
  exact (Nat.not_le_of_gt short) (minimum_wheel_support actual locality sound rejects)

theorem all_parallel_zero (g : Graph) :
    (projection (uniform false g) []).Holds (fun _ => false) := by
  rw [projection,AffineRows.project_exact]
  refine ⟨fun _ => false,fun _ _ => rfl,?_⟩
  intro row listed
  obtain ⟨e,live,rfl⟩ := List.mem_map.mp listed
  obtain ⟨orig,_,rfl⟩ := List.mem_map.mp (open_link.mp live).1
  exact rfl

theorem affine_gaps_of_every_support_width (k : Nat) :
    ∃ g : Graph,
      (projection (uniform false g) []).Holds (fun _ => false) ∧
      (¬ ∃ m,(projection (uniform false g) []).Holds
        (valuation (stride (uniform false g)) m (fun _ => false))) ∧
      ∀ (reads : List Edge) (r : Rule),
        reads ⊆ g.2 → reads.length ≤ k → UsesOnly r reads → SoundForPalettes r → r (fun _ => false) := by
  refine ⟨PaletteWheel.wheel k,all_parallel_zero _,?_,?_⟩
  · intro impossible
    exact PaletteWheel.not_colourable k
      ((parallel_exact _).mp ((palettes_exact _).mpr impossible))
  · intro reads r actual short locality sound
    apply short_wheel_rules_accept actual _ locality sound
    unfold PaletteWheel.rimSize
    omega

def closingInequality (n : Nat) : Cover :=
  (List.range (n+1),((List.range n).map fun i => (i,i+1,true)) ++ [(0,n,false)])

theorem arbitrarily_long_equality_collision (n : Nat) :
    PaletteQuotient.conflict (closingInequality n) = true := by
  have pathTo (i : Nat) (small : i ≤ n) :
      Merge.Walk (PaletteQuotient.equalEdges (closingInequality n)) 0 i := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have row : (i,i+1,true) ∈ openLinks (closingInequality n) := by
        apply open_link.mpr
        exact ⟨List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (by omega))),
          List.mem_range.mpr (by omega),List.mem_range.mpr (by change i+1 < n+1; omega)⟩
      have link : (i,i+1) ∈ PaletteQuotient.equalEdges (closingInequality n) :=
        List.mem_map.mpr ⟨(i,i+1,true),List.mem_filter.mpr ⟨row,rfl⟩,rfl⟩
      exact (ih (by omega)).tail (.inl link)
  have last : (0,n,false) ∈ openLinks (closingInequality n) :=
    open_link.mpr ⟨List.mem_append_right _ List.mem_cons_self,
      List.mem_range.mpr (Nat.zero_lt_succ _),List.mem_range.mpr (Nat.lt_succ_self _)⟩
  have closing : (0,n) ∈ PaletteQuotient.unequalEdges (closingInequality n) :=
    List.mem_map.mpr ⟨(0,n,false),List.mem_filter.mpr ⟨last,rfl⟩,rfl⟩
  exact (PaletteQuotient.conflict_exact _).mpr ⟨(0,n),closing,pathTo n le_rfl⟩

private theorem marked_zero {g : Graph} {e : Link}
    (used : e ∈ openLinks (PaletteFlags.relabelled (uniform false g,[]))) :
    PaletteQuotient.pair e ∈ g.2 ∧ e.2.2 = false := by
  rw [PaletteFlags.relabelled_scoped] at used
  obtain ⟨row,live,rfl⟩ := List.mem_map.mp used
  obtain ⟨edge,present,rfl⟩ := List.mem_map.mp (open_link.mp live).1
  exact ⟨present,rfl⟩

private theorem zero_has_no_collisions {g : Graph} (noLoops : ∀ e ∈ g.2,e.1 ≠ e.2) :
    PaletteQuotient.conflict (PaletteFlags.relabelled (uniform false g,[])) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  let marked := PaletteFlags.relabelled (uniform false g,[])
  obtain ⟨e,negative,path⟩ := (PaletteQuotient.conflict_exact marked).mp bad
  have present : e ∈ g.2 := by
    obtain ⟨row,here,rfl⟩ := List.mem_map.mp negative
    exact (marked_zero (List.mem_filter.mp here).1).1
  have noPositive : ∀ e, e ∉ PaletteQuotient.equalEdges marked := by
    intro e used
    obtain ⟨row,here,_⟩ := List.mem_map.mp used
    have ⟨live,yes⟩ := List.mem_filter.mp here
    exact Bool.false_ne_true ((marked_zero live).2.symm.trans yes)
  have eq := Merge.walk_eq id (fun x y arc =>
    arc.elim (fun h => (noPositive _ h).elim) (fun h => (noPositive _ h).elim)) path
  exact noLoops e present eq

theorem wheel_survives_both_preprocessing_checks (n : Nat) :
    ∃ residual,PaletteFlags.reduce (uniform false (PaletteWheel.wheel n),[]) = some residual ∧
      ¬ Colourable residual 3 := by
  let g := PaletteWheel.wheel n
  let q : PaletteFlags.Problem := (uniform false g,[])
  let residual := PaletteQuotient.graph (PaletteFlags.relabelled q)
  have first : PaletteFlags.affineCheck q = true :=
    (AffineRows.test_exact ..).mpr (all_parallel_zero g)
  have second : PaletteFlags.hasLoop residual = false := zero_has_no_collisions (PaletteWheel.loopless n)
  have result : PaletteFlags.reduce q = some residual := by
    unfold PaletteFlags.reduce
    rw [ite_eq_left first]
    change (if PaletteFlags.hasLoop residual then none else some residual) = _
    simp only [second,Bool.false_eq_true,ite_false]
  refine ⟨residual,result,?_⟩
  intro fit
  have model : PairQuotient.Feasible (PaletteFlags.reduce q) := by rw [result]; exact fit
  obtain ⟨m,o,_,valid⟩ := (PaletteFlags.reduce_exact q).mp model
  exact PaletteWheel.not_colourable n
    ((parallel_exact g).mp ((colourable_exact ..).mpr ⟨m,o,valid⟩))

end CanonicalResidual.ColourApexFold.SignedPairs.PaletteLocality
