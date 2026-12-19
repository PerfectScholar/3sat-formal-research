import ResidualColourNeighbourhoodBoundaryNAEEdgeDecodeSolve

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

open Cslib.Logic.PL

set_option maxRecDepth 17000
set_option maxHeartbeats 1200000

private def bankTags (ts : List Tag) (e : Edge) : List Tag :=
  ((bank ts e false).map (fun l => (e,false,l))) ++
    ((bank ts e true).map (fun l => (e,true,l)))

private theorem bank_tags_mem {ts : List Tag} {e : Edge} {t : Tag} (used : t ∈ bankTags ts e) :
    t.1 = e ∧ t ∈ ts := by
  rcases List.mem_append.mp used with inL | inR
  · obtain ⟨l,member,rfl⟩ := List.mem_map.mp inL
    exact ⟨rfl,mem_bank.mp member⟩
  · obtain ⟨l,member,rfl⟩ := List.mem_map.mp inR
    exact ⟨rfl,mem_bank.mp member⟩

private theorem bank_tags_unique (ts : List Tag) (e : Edge) : (bankTags ts e).Nodup := by
  have inj (c : Bool) : Function.Injective (fun l : Lit => (e,c,l)) :=
    fun l m eq => congrArg (fun t : Tag => t.2.2) eq
  have unique (c : Bool) : (bank ts e c).Nodup := List.nodup_dedup _
  refine List.nodup_append.mpr ⟨(unique false).map (inj false),(unique true).map (inj true),?_⟩
  intro u hu v hv same
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hv
  exact Bool.false_ne_true (congrArg (fun t : Tag => t.2.1) same)

private theorem joined_bank_unique (ts : List Tag) {es : List Edge} (distinct : es.Nodup) :
    (es.flatMap (bankTags ts)).Nodup := by
  induction es with
  | nil => exact List.nodup_nil
  | cons e rest ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨bank_tags_unique ts e,ih tail,?_⟩
    intro t ht u hu same
    obtain ⟨k,used,inBank⟩ := List.mem_flatMap.mp hu
    exact off (by rw [← (bank_tags_mem ht).1,same,(bank_tags_mem inBank).1]; exact used)

private theorem recipe_length {e : Edge} {b : Banks} {g : Formula} (found : recipe e b = some g) :
    g.length ≤ b.1.length + b.2.length := by
  rcases recipe_spec found with ⟨rfl,_⟩ | ⟨r,s,_,rfl⟩
  · exact Nat.zero_le _
  · exact emit_length e b r s

private theorem total_length {ts : List Tag} {es : List Edge}
    (accepted : ∀ e ∈ es, ∃ g, recipe e (banks ts e) = some g) :
    (es.flatMap (fun e => (recipe e (banks ts e)).getD [])).length ≤ (es.flatMap (bankTags ts)).length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    obtain ⟨g,found⟩ := accepted e List.mem_cons_self
    have here := recipe_length found
    have left : g.length ≤ (bankTags ts e).length := by
      simpa [bankTags,banks] using here
    have later := ih (fun p used => accepted p (List.mem_cons_of_mem _ used))
    simp only [List.flatMap_cons,List.length_append,found,Option.getD_some]
    exact Nat.add_le_add left later

theorem decode_non_growing {f g : Formula} {h : List Nat} (found : decode f h = some g) :
    g.length ≤ f.length := by
  obtain ⟨ts,read,assembly⟩ := Option.bind_eq_some_iff.mp found
  have accepted := (assemble_spec assembly).1
  have noDuplicate : (edges ts).Nodup := List.nodup_dedup _
  have sub : (List.flatMap (bankTags ts) (edges ts)).Subperm ts :=
    List.subperm_of_subset (joined_bank_unique ts noDuplicate) (fun t used => by
      obtain ⟨e,_,inBank⟩ := List.mem_flatMap.mp used
      exact (bank_tags_mem inBank).2)
  have bounded := (total_length accepted).trans sub.length_le
  have byRows : ts.length ≤ f.length := by
    rw [(read_tags_spec read).1]
    exact List.length_filterMap_le _ _
  change (if ((edges ts).map (fun e => recipe e (banks ts e))).all Option.isSome then _ else _) = _ at assembly
  split at assembly
  next _ =>
    obtain rfl := (Option.some.inj assembly).symm
    simpa only [List.flatMap_map,Function.comp_def] using bounded.trans byRows
  next _ => contradiction

private theorem selected_scope {e : Edge} {r : Lit} {left : Row} {side : Bool}
    {q : Row} (inRows : q ∈ selected e r side left) {l : Lit} (used : l ∈ q) :
    l.1 = e.1 ∨ l.1 = r.1 ∨ ∃ m ∈ left, l.1 = m.1 := by
  obtain ⟨m,inLeft,rfl⟩ := List.mem_map.mp inRows
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨m,inLeft,rfl⟩)

theorem recipe_scope {e : Edge} {b : Banks} {g : Formula} (read : recipe e b = some g)
    {x : Nat} (used : x ∈ g.vars) :
    x = e.1 ∨ (∃ l ∈ b.1, x = l.1) ∨ (∃ l ∈ b.2, x = l.1) := by
  rcases recipe_spec read with ⟨rfl,_⟩ | ⟨r,s,found,rfl⟩
  · exact (List.not_mem_nil used).elim
  obtain ⟨hr,hs,same⟩ := shared_anchor_spec found
  obtain ⟨q,inRows,bit,member⟩ := CNF.mem_vars.mp used
  let left := requirements b.1 r
  let right := requirements b.2 s
  change q ∈ (if useCross left right then cross r s left right
    else selected e r true left ++ selected e s false right) at inRows
  split at inRows
  · obtain ⟨l,inLeft,printed⟩ := List.mem_flatMap.mp inRows
    obtain ⟨m,inRight,rfl⟩ := List.mem_map.mp printed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with picked | picked | picked
    · exact Or.inr (Or.inl ⟨r,hr,(Prod.mk.inj picked).1⟩)
    · exact Or.inr (Or.inl ⟨l,List.filter_sublist.subset inLeft,(Prod.mk.inj picked).1⟩)
    · exact Or.inr (Or.inr ⟨m,List.filter_sublist.subset inRight,(Prod.mk.inj picked).1⟩)
  · rcases List.mem_append.mp inRows with inLeft | inRight
    · rcases selected_scope inLeft member with inner | anchor | ⟨l,near,same⟩
      · exact Or.inl inner
      · exact Or.inr (Or.inl ⟨r,hr,anchor⟩)
      · exact Or.inr (Or.inl ⟨l,List.filter_sublist.subset near,same⟩)
    · rcases selected_scope inRight member with inner | anchor | ⟨l,near,same⟩
      · exact Or.inl inner
      · exact Or.inr (Or.inr ⟨s,hs,anchor⟩)
      · exact Or.inr (Or.inr ⟨l,List.filter_sublist.subset near,same⟩)

theorem decode_omits_second {f g : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) (assembly : assemble ts = some g)
    {e : Edge} (has : e ∈ edges ts) : e.2 ∉ g.vars := by
  intro live
  obtain ⟨t,member,eq⟩ := mem_edges.mp has
  have scope := tags_scope read t member
  have inside : e.2 ∈ h := eq ▸ scope.2.1
  have ordered : e.1 < e.2 := eq ▸ scope.2.2.1
  have choices := (assemble_spec assembly).1
  obtain ⟨r,fromG,bit,inRow⟩ := CNF.mem_vars.mp live
  have structureEq : g = (edges ts).flatMap (fun p => (recipe p (banks ts p)).getD []) := by
    change (if ((edges ts).map (fun e => recipe e (banks ts e))).all Option.isSome then _ else _) = _ at assembly
    split at assembly
    · exact (Option.some.inj assembly).symm.trans (by rw [List.flatMap_map])
    · contradiction
  rw [structureEq] at fromG
  obtain ⟨p,used,contains⟩ := List.mem_flatMap.mp fromG
  obtain ⟨chunk,printed⟩ := choices p used
  rw [printed,Option.getD_some] at contains
  have inChunk := CNF.mem_vars.mpr ⟨r,contains,bit,inRow⟩
  rcases recipe_scope printed inChunk with pivot | ⟨l,inBank,whereX⟩ | ⟨l,inBank,whereX⟩
  · have same := safe_edges (read_tags_spec read).2.1 has used (Or.inr rfl) (Or.inl pivot)
    rw [← same] at pivot
    exact (Nat.ne_of_lt ordered) pivot.symm
  · exact (tags_scope read (p,false,l) (mem_bank.mp inBank)).2.2.2 (whereX ▸ inside)
  · exact (tags_scope read (p,true,l) (mem_bank.mp inBank)).2.2.2 (whereX ▸ inside)

private def denseBanks : Banks :=
  ([(0,true),(1,true),(2,true),(3,true)],[(0,false),(4,true),(5,true),(6,true)])

private def denseOutput : Formula := (recipe (10,11) denseBanks).getD []

theorem dense_keeps_one_selector :
    denseOutput.length = 6 ∧ 10 ∈ denseOutput.vars ∧ 11 ∉ denseOutput.vars := by
  decide +kernel

private def separatedBanks : Banks :=
  ([(0,true),(1,true)],[(2,true),(3,true)])

theorem disjoint_banks_declined : recipe (10,11) separatedBanks = none := by
  decide

private def disconnectedBad (x : Nat) : Bool := x == 1 || x == 3

private def disconnectedRepair (x : Nat) : Nat → Bool :=
  assignAt disconnectedBad x (!(disconnectedBad x))

private theorem disconnected_rejected : ¬ Block disconnectedBad separatedBanks := by
  unfold Block separatedBanks Coherent
  decide +kernel

private theorem disconnected_repaired :
    ∀ x ∈ ([0,1,2,3] : List Nat), Block (disconnectedRepair x) separatedBanks := by
  unfold Block separatedBanks Coherent
  decide +kernel

/-- Two disjoint equality alternatives need a row with four names if the
entire relation is expressed directly in signed NAE clauses. -/
theorem disjoint_banks_need_width_four (g : Formula)
    (exactBoundary : ∀ a, g.evalNAE a = true ↔ Block a separatedBanks) :
    ∃ r ∈ g, 4 ≤ r.length := by
  have missing : g.evalNAE disconnectedBad ≠ true :=
    fun good => disconnected_rejected ((exactBoundary _).mp good)
  have rejected : ∃ r ∈ g, ¬ Mix disconnectedBad r := by
    classical
    by_contra all
    push Not at all
    exact missing ((models_iff _ _).mpr all)
  obtain ⟨r,used,notMix⟩ := rejected
  have fields : List.Subset [0,1,2,3] (r.map Prod.fst) := by
    intro x repair
    by_contra absent
    have good := (models_iff _ _).mp
      ((exactBoundary _).mpr (disconnected_repaired x repair)) r used
    have same : ∀ y ∈ CNF.vars ([r] : Formula), disconnectedBad y = disconnectedRepair x y := by
      intro y member
      have different : y ≠ x := fun eq => absent (by simpa [vars_cons,eq] using member)
      simp [disconnectedRepair,assignAt,different]
    have model : CNF.evalNAE (disconnectedRepair x) [r] = true :=
      (models_iff _ _).mpr (fun q hq => (List.mem_singleton.mp hq).symm ▸ good)
    have better := (CNF.evalNAE_congr same).trans model
    exact notMix ((models_iff disconnectedBad [r]).mp better r List.mem_cons_self)
  have four : ([0,1,2,3] : List Nat).Subperm (r.map Prod.fst) :=
    List.subperm_of_subset (by decide) fields
  exact ⟨r,used,four.length_le.trans_eq (List.length_map Prod.fst)⟩

#print axioms decode_non_growing
#print axioms decode_omits_second
#print axioms dense_keeps_one_selector
#print axioms disjoint_banks_declined
#print axioms disjoint_banks_need_width_four

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeQuotientSolver

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence
open CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

set_option maxRecDepth 17000
set_option maxHeartbeats 1900000

private abbrev G := CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre.image

private def source (switched : Bool) : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,switched)]]

private theorem source_width (switch : Bool) : (source switch).IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by cases switch <;> decide)

private theorem source_sat (switch : Bool) : (source switch).NAESatisfiable ↔ switch = true := by
  cases switch
  · constructor
    · rintro ⟨a,live⟩
      cases av : a 0 <;> cases bv : a 1 <;> cases cv : a 2 <;>
        simp [source,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,
          Clause.eval_cons,Clause.eval_nil,Literal.eval,av,bv,cv] at live
    · intro impossible
      contradiction
  · exact iff_of_true ⟨fun x => x == 0,by decide⟩ rfl

private def compiled (b : Bool) : Formula :=
  (decode (G (source b)) (inferredMask (G (source b)))).getD []

private theorem actually_decoded (b : Bool) :
    decode (G (source b)) (inferredMask (G (source b))) = some (compiled b) := by
  cases b <;> decide +kernel

private theorem new_decides (b : Bool) : solveSource (G (source b)) = some b := by
  have ready := actually_decoded b
  have width : (compiled b).IsExactThreeDistinct :=
    (EUThreeSAT.syntaxCheck_iff _).mp (by cases b <;> decide +kernel)
  have common : shares (compiled b) 2 = true := by cases b <;> decide +kernel
  obtain ⟨answer,hit⟩ := Option.isSome_iff_exists.mp (decoded_decides_of_common width common)
  have used : solveMasked (G (source b)) (inferredMask (G (source b))) = some answer := by
    simp [solveMasked,ready,hit]
  have relation := (solve_masked_exact used).trans
    ((CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre.image_sat (source_width b)).trans
      (source_sat b))
  have equal : answer = b := Bool.eq_iff_iff.mpr relation
  simp [solveSource,used,equal]

theorem matched_masks_and_boundaries :
    (G (source false)).map (List.map Prod.fst) = (G (source true)).map (List.map Prod.fst) ∧
    inferredMask (G (source false)) = inferredMask (G (source true)) ∧
    (compiled false).length = 4 ∧ (compiled true).length = 4 := by
  decide +kernel

theorem raw_matched_decisions :
    solveCNF (rawColourQuery (graph (bank (G (source false))))) = some false ∧
    solveCNF (rawColourQuery (graph (bank (G (source true))))) = some true := by
  exact ⟨(raw_image_replay
    (CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre.image_exact_three _)).trans (new_decides false),
    (raw_image_replay
      (CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre.image_exact_three _)).trans (new_decides true)⟩

#print axioms matched_masks_and_boundaries
#print axioms raw_matched_decisions

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeQuotientSolver

