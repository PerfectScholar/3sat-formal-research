import ResidualNAECapacity

/-! The original augmented pipeline passes an unchanged canonical key to the interface search. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

theorem augmented_key {edges : Hypergraph} {f : CNF Nat} (form : Augmented edges f) :
    CanonicalResidual.encode f = CanonicalResidual.encode (encode edges) := by
  apply Finset.Subset.antisymm
  · intro c hc
    obtain ⟨packed,noTaut⟩ := Finset.mem_filter.mp hc
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp packed
    rcases form.rows r (List.mem_toFinset.mp hr) with valid | ⟨e,he,b,equal⟩
    · exact (noTaut (valid_row_tautological valid)).elim
    · have original : row e b ∈ encode edges := mem_encode.mpr ⟨e,he,b,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨row e b,List.mem_toFinset.mpr original,equal.symm⟩,noTaut⟩
  · intro c hc
    obtain ⟨packed,noTaut⟩ := Finset.mem_filter.mp hc
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp packed
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨r,List.mem_toFinset.mpr (form.original (List.mem_toFinset.mp hr)),rfl⟩,noTaut⟩

private theorem cleaned_augmented {edges : Hypergraph} {f : CNF Nat} (form : Augmented edges f) :
    Augmented edges (Obligation.cleanRows f) := by
  refine ⟨fun r hr => form.width r (List.mem_filter.mp hr).1,?_,
    fun r hr => form.rows r (List.mem_filter.mp hr).1⟩
  intro r hr
  apply List.mem_filter.mpr
  refine ⟨form.original hr,decide_eq_true ?_⟩
  intro taut
  obtain ⟨e,_,b,rfl⟩ := mem_encode.mp hr
  apply original_not_valid b
  intro a
  obtain ⟨l,hl,yes⟩ := CanonicalResidual.tautology_hit a taut
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_toFinset.mp hl,yes⟩

private theorem augmented_explained {edges : Hypergraph} {f : CNF Nat} (form : Augmented edges f) :
    ConsequenceClosure.Subsumes (encode edges) f := by
  intro r hr
  rcases form.rows r hr with valid | ⟨e,he,b,same⟩
  · exact .inl valid
  · exact .inr ⟨row e b,mem_encode.mpr ⟨e,he,b,rfl⟩,fun _ h =>
      List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr h)⟩

private theorem drop_eq_erase (f : CNF Nat) (plan : CanonicalResidual.Row) :
    Obligation.drop f plan = UniformAutarky.erase (Obligation.names plan).toList f := by
  have member (v : Nat) : (Obligation.names plan).toList.contains v =
      decide (v ∈ Obligation.names plan) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [Obligation.drop,UniformAutarky.erase,UniformAutarky.touches,member]

theorem clean_repair_declines {edges : Hypergraph} {f : CNF Nat} (form : Augmented edges f)
    (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (cap : Nat) :
    Obligation.findRepair (Obligation.cleanRows f) cap = none := by
  let clean := Obligation.cleanRows f
  have cleanForm := cleaned_augmented form
  have no : ¬ clean.Satisfiable := by
    rintro ⟨a,model⟩
    exact bad ⟨a,eval_encode.mp ((CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (cleanForm.original hr))⟩
  cases found : Obligation.findRepair clean cap with
  | none => rfl
  | some plan =>
    let names := (Obligation.names plan).toList
    have unchanged := drop_eq_erase clean plan
    have badErase : ¬ (UniformAutarky.erase names clean).Satisfiable := fun model =>
      no ((Obligation.drop_sat found).mp (unchanged.symm ▸ model))
    have keeps := erase_retains_original minimal (augmented_explained cleanForm) cleanForm.original badErase
    have same : UniformAutarky.erase names clean = clean := by
      apply List.filter_eq_self.mpr
      intro r hr
      have noTaut := of_decide_eq_true (List.mem_filter.mp hr).2
      obtain ⟨e,he,b,eq⟩ := (cleanForm.rows r hr).resolve_left
        (fun valid => noTaut (valid_row_tautological valid))
      have raw : row e b ∈ encode edges := mem_encode.mpr ⟨e,he,b,rfl⟩
      have avoid := (UniformAutarky.mem_erase.mp (keeps raw)).2
      have retained : r ∈ UniformAutarky.erase names clean := UniformAutarky.mem_erase.mpr
        ⟨hr,fun l hl => avoid l (List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr hl))⟩
      exact (List.mem_filter.mp retained).2
    have strict := Obligation.drop_decreases found
    rw [unchanged,same] at strict
    exact (Nat.lt_irrefl _ strict).elim

theorem preprocess_key {edges : Hypergraph} {f : CNF Nat} (form : Augmented edges f)
    (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    CanonicalResidual.encode (Obligation.preprocess f) = CanonicalResidual.encode (encode edges) := by
  let clean := Obligation.cleanRows f
  have none : Obligation.findRepair clean (Obligation.logCap clean) = none :=
    clean_repair_declines form bad minimal (Obligation.logCap clean)
  have stable (fuel : Nat) : Obligation.reduce (Obligation.logCap clean) fuel clean = clean := by
    cases fuel <;> simp [Obligation.reduce,none]
  have equal : Obligation.preprocess f = clean := stable _
  rw [equal,augmented_key (cleaned_augmented form)]

theorem entry_reaches_interface (k outer cap : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 5 (k+2))) (large : 16 ≤ edges.card)
    (bad : ¬ ∃ a, Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    let key := CanonicalResidual.encode (encode edges)
    TwoTerminal.decideWithProjection k outer cap (encode edges) =
      InterfaceSplit.solveUsing (InterfaceRepairs.choose cap) outer cap (CanonicalResidual.vars key).card key := by
  let closed := ConsequenceClosure.closedFormula (encode edges)
  let trimmed := (TwoLayerRecovery.step closed).dedup
  let prepared := AutarkyProfile.prepare trimmed
  have five : LargeUnions edges 5 := fun t h live n => expand t h live (n.trans (le_max_left ..))
  have two : LargeUnions edges 2 := fun t h live n => five t h live (n.trans (by decide))
  have form : Augmented edges prepared := fallback_preparation_augmented size five bad minimal
  have closureForm : Augmented edges closed := augmented_of_between size five
    (fun _ hr => List.mem_append_left _ hr) (fun _ hr => hr)
  have widthClosed : BinaryLookahead.widthTest closed = true := List.all_eq_true.mpr
    (fun r hr => decide_eq_true (closureForm.width r hr))
  have trimmedSub : trimmed ⊆ closed := fun _ hr => (TwoLayerRecovery.step_sublist closed).subset
    (List.mem_dedup.mp hr)
  have widthTrimmed : BinaryLookahead.widthTest trimmed = true := List.all_eq_true.mpr
    (fun r hr => decide_eq_true (closureForm.width r (trimmedSub hr)))
  have noBatch := batch_declines_augmented size form (fallback_preparation_capacity size large)
  have output := (augmented_prepare size form).1
  have sourceWidth : (prepared.all fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (form.width r hr))
  have outputWidth : ((LocalBinary.output (BinaryPairScan.prepare prepared)).all
      fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (output.width r hr))
  rw [entry_reaches_exact_fallback k outer cap size expand bad minimal]
  change TwoLayerRecovery.decideWithBoth outer cap closed = _
  unfold TwoLayerRecovery.decideWithBoth
  rw [ite_eq_left widthClosed]
  change AutarkyProfile.decideWithProfiles outer cap trimmed = _
  unfold AutarkyProfile.decideWithProfiles
  rw [ite_eq_left widthTrimmed]
  change BinaryLookahead.decideWithLookahead outer cap prepared = _
  simp only [BinaryLookahead.decideWithLookahead,common_declines_augmented size form bad,
    lookahead_declines_augmented size two form bad]
  change (if prepared.all (fun r => decide (r.length ≤ 3)) then
      match BatchBinary.run (BinaryPairScan.prepare prepared) with
      | some binary => Cslib.Complexity.TwoSAT.solve binary
      | none => InterfaceRepairs.decideWithRepairs outer cap (LocalBinary.output (BinaryPairScan.prepare prepared))
    else false) = _
  rw [ite_eq_left sourceWidth,noBatch]
  simp only [InterfaceRepairs.decideWithRepairs,outputWidth,Bool.true_and]
  rw [preprocess_key output bad minimal]

theorem minimal_interface_witness (k : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 16 (k+2))) (bad : ¬ ∃ a, Coloring edges a) :
    ∃ small : Hypergraph, small ⊆ edges ∧ ¬ (encode small).Satisfiable ∧
      (∀ e ∈ small, ∃ a, Coloring (small.erase e) a) ∧
      ∀ outer cap,
        let key := CanonicalResidual.encode (encode small)
        TwoTerminal.decideWithProjection k outer cap (encode small) =
          InterfaceSplit.solveUsing (InterfaceRepairs.choose cap) outer cap (CanonicalResidual.vars key).card key := by
  obtain ⟨small,sub,unsat,minimal⟩ := minimal_noncolorable_subgraph edges bad
  have uniform : ThreeUniform small := fun e he => size e (sub he)
  have threshold : LargeUnions small 16 :=
    fun t ht live n => expand t (ht.trans sub) live (n.trans (le_max_left ..))
  have localExp : LargeUnions small (max 5 (k+2)) :=
    fun t ht live n => expand t (ht.trans sub) live (n.trans (max_le_max (by decide) le_rfl))
  have large := (more_than_threshold_of_noncolorable uniform threshold unsat).le
  exact ⟨small,sub,fun ⟨a,m⟩ => unsat ⟨a,eval_encode.mp m⟩,minimal,fun outer cap =>
    entry_reaches_interface k outer cap uniform localExp large unsat minimal⟩

private theorem local_colours_of_missing_name {edges : Hypergraph}
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (side : Finset Nat)
    {v : Nat} (live : v ∈ CanonicalResidual.vars (CanonicalResidual.encode (encode edges)))
    (off : v ∉ side) :
    CanonicalResidual.Sat (InterfaceSplit.localKey (CanonicalResidual.encode (encode edges)) side) := by
  obtain ⟨c,hc,sign,lit⟩ := CanonicalResidual.mem_vars.mp live
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
  obtain ⟨removed,he,b,rfl⟩ := mem_encode.mp (List.mem_toFinset.mp hr)
  have vertex : v ∈ removed := (mem_row.mp (List.mem_toFinset.mp lit)).1
  obtain ⟨a,model⟩ := minimal removed he
  refine ⟨a,?_⟩
  intro rowKey included
  obtain ⟨whole,inside⟩ := Finset.mem_filter.mp included
  obtain ⟨original,seen,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp whole).1
  obtain ⟨e,he,sign,rfl⟩ := mem_encode.mp (List.mem_toFinset.mp seen)
  have different : e ≠ removed := by
    intro same
    subst e
    apply off
    exact inside (Obligation.mem_names.mpr ⟨sign,List.mem_toFinset.mpr (mem_row.mpr ⟨vertex,rfl⟩)⟩)
  have correct := (CNF.eval_eq_true_iff ..).mp (eval_encode.mpr model) _
    (mem_encode.mpr ⟨e,Finset.mem_erase.mpr ⟨different,he⟩,sign,rfl⟩)
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp correct
  exact ⟨l,List.mem_toFinset.mpr hl,value⟩

theorem interface_trial_declines {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (cap : Nat) (side : Finset Nat) :
    InterfaceRepairs.trySplit cap (CanonicalResidual.encode (encode edges)) side = none := by
  let f := CanonicalResidual.encode (encode edges)
  cases found : InterfaceRepairs.trySplit cap f side with
  | none => rfl
  | some out =>
    obtain ⟨g,h⟩ := out
    obtain ⟨⟨p,q⟩,_,passed⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨_,left,right⟩ := InterfaceRepairs.checkPair_found passed
    have leftVars := Phase.check_sound left
    have rightVars := Phase.check_sound right
    obtain ⟨a,ha⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt leftVars.2)
    obtain ⟨b,hb⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt rightVars.2)
    have inFleft := BatchSeparators.active_mono (show InterfaceSplit.localKey f side ⊆ f from
      Finset.filter_subset ..) ha
    have inFright := BatchSeparators.active_mono (show
      InterfaceSplit.localKey f (CanonicalResidual.vars f \ side) ⊆ f from Finset.filter_subset ..) hb
    have leftOff : a ∉ CanonicalResidual.vars f \ side := fun meets =>
      (Finset.mem_sdiff.mp meets).2 (InterfaceSplit.local_vars f side ha)
    have rightOff := (Finset.mem_sdiff.mp (InterfaceSplit.local_vars f (CanonicalResidual.vars f \ side) hb)).2
    have yes := (InterfaceRepairs.trySplit_sound found).1.mpr
      ⟨leftVars.1.mpr (local_colours_of_missing_name minimal side inFright rightOff),
        rightVars.1.mpr (local_colours_of_missing_name minimal _ inFleft leftOff)⟩
    obtain ⟨model,correct⟩ := (CanonicalResidual.sat_encode _).mp yes
    exact (bad ⟨model,eval_encode.mp correct⟩).elim

theorem interface_declines {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (cap : Nat) :
    InterfaceRepairs.choose cap (CanonicalResidual.encode (encode edges)) = none := by
  let f := CanonicalResidual.encode (encode edges)
  cases found : InterfaceRepairs.choose cap f with
  | none => rfl
  | some out =>
    obtain ⟨⟨s,a,b⟩,_,selected⟩ := List.exists_of_findSome?_eq_some found
    change InterfaceRepairs.trySplit cap f (InterfaceSplit.cone f a b s) = some out at selected
    have denied : InterfaceRepairs.trySplit cap f (InterfaceSplit.cone f a b s) = none :=
      interface_trial_declines bad minimal cap (InterfaceSplit.cone f a b s)
    rw [denied] at selected
    contradiction

private theorem interface_continues_to_batch {edges : Hypergraph} (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) (outer cap fuel : Nat) :
    let key := CanonicalResidual.encode (encode edges)
    InterfaceSplit.solveUsing (InterfaceRepairs.choose cap) outer cap fuel key =
      BatchSeparators.solve outer cap key := by
  cases fuel with
  | zero => rfl
  | succ n => simp [InterfaceSplit.solveUsing,interface_declines bad minimal cap]

theorem entry_reaches_batch_separators (k outer cap : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 5 (k+2))) (large : 16 ≤ edges.card)
    (bad : ¬ ∃ a, Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    TwoTerminal.decideWithProjection k outer cap (encode edges) =
      BatchSeparators.solve outer cap (CanonicalResidual.encode (encode edges)) := by
  exact (entry_reaches_interface k outer cap size expand large bad minimal).trans
    (interface_continues_to_batch bad minimal outer cap _)

theorem minimal_batch_separator_witness (k : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 16 (k+2))) (bad : ¬ ∃ a, Coloring edges a) :
    ∃ small : Hypergraph, small ⊆ edges ∧ ¬ (encode small).Satisfiable ∧
      ∀ outer cap, TwoTerminal.decideWithProjection k outer cap (encode small) =
        BatchSeparators.solve outer cap (CanonicalResidual.encode (encode small)) := by
  obtain ⟨small,sub,unsat,minimal,entry⟩ := minimal_interface_witness k size expand bad
  have noColour : ¬ ∃ a, Coloring small a := fun ⟨a,m⟩ => unsat ⟨a,eval_encode.mpr m⟩
  exact ⟨small,sub,unsat,fun outer cap => (entry outer cap).trans
    (interface_continues_to_batch noColour minimal outer cap _)⟩

theorem canonical_ternary {edges : Hypergraph} (size : ThreeUniform edges) :
    ∀ row ∈ CanonicalResidual.encode (encode edges), row.card = 3 := by
  intro rowKey listed
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp listed).1
  have shape := uniform_encode edges size r (List.mem_toFinset.mp hr)
  exact (List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst shape.2.1)).trans shape.1

theorem minimal_one_component {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    let key := CanonicalResidual.encode (encode edges)
    Components.blocks key = {CanonicalResidual.vars key} := by
  let f := CanonicalResidual.encode (encode edges)
  have width : ∀ r ∈ f, r.card = 3 := canonical_ternary size
  have noEmpty : (∅ : CanonicalResidual.Row) ∉ f := by
    intro h
    have wrong := width _ h
    simp at wrong
  have noSat : ¬ CanonicalResidual.Sat f := by
    intro yes
    obtain ⟨a,m⟩ := (CanonicalResidual.sat_encode _).mp yes
    exact bad ⟨a,eval_encode.mp m⟩
  have blocked : ∃ S ∈ Components.blocks f, ¬ CanonicalResidual.Sat (Components.part f S) := by
    by_contra none
    apply noSat
    refine (Components.sat_iff f).mpr ⟨noEmpty,fun S h => ?_⟩
    by_contra cannot
    exact none ⟨S,h,cannot⟩
  obtain ⟨S,listed,noPart⟩ := blocked
  have full : S = CanonicalResidual.vars f := by
    apply Finset.Subset.antisymm (Components.block_within listed)
    intro v hv
    by_contra off
    apply noPart
    obtain ⟨a,holds⟩ := local_colours_of_missing_name minimal S hv off
    refine ⟨a,fun r hr => holds r (Finset.mem_filter.mpr ⟨(CanonicalResidual.mem_touched.mp hr).1,?_⟩)⟩
    intro w hw
    obtain ⟨b,yes⟩ := Obligation.mem_names.mp hw
    have contained := Components.block_closed listed (CanonicalResidual.mem_vars.mpr ⟨r,hr,b,yes⟩)
    simpa using contained
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨full ▸ listed,?_⟩
  intro T other
  by_contra distinct
  have ne : T ≠ S := fun eq => distinct (eq.trans full)
  obtain ⟨v,hv⟩ := Components.block_nonempty other
  exact (Finset.disjoint_left.mp (Components.blocks_disjoint f other listed ne) hv)
    (full.symm ▸ Components.block_within other hv)

theorem batch_starts_from_one_piece (outer cap : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    let key := CanonicalResidual.encode (encode edges)
    BatchSeparators.solve outer cap key =
      BatchSeparators.solvePiece outer cap (CanonicalResidual.vars key).card key := by
  let f := CanonicalResidual.encode (encode edges)
  have width : ∀ r ∈ f, r.card = 3 := canonical_ternary size
  have noEmpty : (∅ : CanonicalResidual.Row) ∉ f := by
    intro hr
    have wrong := width _ hr
    simp at wrong
  have parts : Components.blocks f = {CanonicalResidual.vars f} := minimal_one_component size bad minimal
  have unchanged : Components.part f (CanonicalResidual.vars f) = f := by
    apply Finset.Subset.antisymm (fun _ r => (CanonicalResidual.mem_touched.mp r).1)
    intro r hr
    obtain ⟨l,hl⟩ := Finset.card_pos.mp (by rw [width r hr]; decide)
    exact CanonicalResidual.mem_touched.mpr ⟨hr,l,hl,CanonicalResidual.mem_vars.mpr ⟨r,hr,l.2,hl⟩⟩
  apply Bool.eq_iff_iff.mpr
  change BatchSeparators.solve outer cap f = true ↔
    BatchSeparators.solvePiece outer cap (CanonicalResidual.vars f).card f = true
  simp [BatchSeparators.solve,noEmpty,parts,unchanged]

theorem entry_reaches_one_piece (k outer cap : Nat) {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges (max 5 (k+2))) (large : 16 ≤ edges.card)
    (bad : ¬ ∃ a, Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    let key := CanonicalResidual.encode (encode edges)
    TwoTerminal.decideWithProjection k outer cap (encode edges) =
      BatchSeparators.solvePiece outer cap (CanonicalResidual.vars key).card key :=
  (entry_reaches_batch_separators k outer cap size expand large bad minimal).trans
    (batch_starts_from_one_piece outer cap size bad minimal)

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.clean_repair_declines
#print axioms CanonicalResidual.NAE.entry_reaches_interface
#print axioms CanonicalResidual.NAE.minimal_interface_witness
#print axioms CanonicalResidual.NAE.entry_reaches_batch_separators
#print axioms CanonicalResidual.NAE.minimal_batch_separator_witness
#print axioms CanonicalResidual.NAE.minimal_one_component
#print axioms CanonicalResidual.NAE.batch_starts_from_one_piece
#print axioms CanonicalResidual.NAE.entry_reaches_one_piece
