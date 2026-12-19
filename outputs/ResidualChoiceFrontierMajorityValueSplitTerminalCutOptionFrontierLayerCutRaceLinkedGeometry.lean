import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceLinked

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

open SignedSharing (Form Triple encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000

private theorem linked_row_attachment {n : Nat} {r : Triple} (used : r ∈ (linked n).1) :
    firstExtra n ∈ Pivot.rowNames r ∨ ∃ i < n, blockName i 0 ∈ Pivot.rowNames r := by
  rcases List.mem_append.mp used with prior | added
  · rcases List.mem_append.mp prior with base | pair
    · obtain ⟨i,hi,row⟩ := base_row_block base
      right
      refine ⟨i,hi,?_⟩
      simp only [blockRows,List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl | rfl | rfl <;> simp [Pivot.rowNames]
    · left
      simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at pair
      rcases pair with rfl | rfl <;> simp [Pivot.rowNames]
  · left
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp added
    simp [connector,Pivot.rowNames]

theorem linked_single_body (n : Nat) :
    ∃ region, Ports.parts (linked n).1 (linked n).2 = [region] ∧
      Ports.body (linked n).1 region = (linked n).1 := by
  have rootLive : firstExtra n ∈ Ports.interiorNames (linked n).1 (linked n).2 := by
    apply Ports.mem_interiorNames.mpr
    refine ⟨List.mem_flatMap.mpr ⟨_,(twin_rows_linked n).1,by simp [Pivot.rowNames]⟩,?_,?_⟩
    · change firstExtra n ≠ 0
      unfold firstExtra
      omega
    · change firstExtra n ≠ 1
      unfold firstExtra
      omega
  obtain ⟨region,part,root⟩ := Ports.part_of_name rootLive
  have closed := Ports.parts_closed part
  have spread {r : Triple} (used : r ∈ (linked n).1) {u v : Nat}
      (left : u ∈ Pivot.rowNames r) (right : v ∈ Pivot.rowNames r)
      (hold : u ∈ region) (apart0 : v ≠ 0) (apart1 : v ≠ 1) : v ∈ region := by
    have marked := (Ports.touches_exact region r).mpr ⟨u,left,hold⟩
    have body := List.mem_filter.mpr ⟨used,marked⟩
    exact (closed r body v right).resolve_right (fun p => p.elim apart0 apart1)
  have blockInside {i : Nat} (hi : i < n) : blockName i 0 ∈ region := by
    apply spread (tether_row hi) (u := firstExtra n) (by simp [connector,Pivot.rowNames])
      (by simp [connector,Pivot.rowNames]) root <;> (dsimp [blockName]; omega)
  have rowTouches {r : Triple} (used : r ∈ (linked n).1) : ∃ u ∈ Pivot.rowNames r,u ∈ region := by
    rcases linked_row_attachment used with viaRoot | ⟨i,hi,viaBlock⟩
    · exact ⟨_,viaRoot,root⟩
    · exact ⟨_,viaBlock,blockInside hi⟩
  have allNames (v : Nat) (live : v ∈ Ports.interiorNames (linked n).1 (linked n).2) : v ∈ region := by
    obtain ⟨listed,out0,out1⟩ := Ports.mem_interiorNames.mp live
    obtain ⟨r,hr,hasV⟩ := List.mem_flatMap.mp listed
    obtain ⟨u,hasU,uInside⟩ := rowTouches hr
    exact spread hr hasU hasV uInside out0 out1
  have unique (other : List Nat) (listed : other ∈ Ports.parts (linked n).1 (linked n).2) : other = region := by
    obtain ⟨start,active,eq⟩ := Ports.parts_exact.mp listed
    have atOther : start ∈ other := eq ▸ Ports.flood_exact.mpr ⟨active,.refl⟩
    exact Ports.parts_disjoint listed part atOther (allNames start active)
  have singleton : Ports.parts (linked n).1 (linked n).2 = [region] := by
    have distinct : (Ports.parts (linked n).1 (linked n).2).Nodup := List.nodup_dedup _
    cases shape : Ports.parts (linked n).1 (linked n).2 with
    | nil => rw [shape] at part; exact (List.not_mem_nil part).elim
    | cons first rest =>
      have head : first = region := unique first (shape ▸ List.mem_cons_self)
      have fresh : first ∉ rest := (List.nodup_cons.mp (shape ▸ distinct)).1
      have empty : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v belongs
        have equal := unique v (shape ▸ List.mem_cons_of_mem _ belongs)
        exact fresh ((equal.trans head.symm) ▸ belongs)
      simp [head,empty]
  exact ⟨region,singleton,List.filter_eq_self.mpr (fun r used => (Ports.touches_exact ..).mpr (rowTouches used))⟩

theorem linked_factors_as_one (cap n : Nat) :
    Components.solve cap (linked n) = Dominance.solve cap (linked n) := by
  obtain ⟨region,parts,body⟩ := linked_single_body n
  have ground := ((Ports.components_exact (linked n)).mp (linked_pinned n)).2.1
  have diff : ((linked n).2.1 == (linked n).2.2) = false := rfl
  unfold Components.solve Components.factor Components.reports
  rw [parts,ground,diff]
  simp only [Bool.not_true,Bool.or_self,List.map_cons,List.map_nil,body]
  change Ports.report [Dominance.solve cap (linked n)] = Dominance.solve cap (linked n)
  cases Dominance.solve cap (linked n) with
  | none => rfl
  | some b => cases b <;> rfl

theorem linked_factoring_declines {cap n : Nat} (short : cap < 2^n) :
    Components.solve cap (linked n) = none := by
  rw [linked_factors_as_one,linked_dominance_declines short]

private abbrev U := encUnary
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Q := encPair encForm E

theorem linked_poly : ComputableInPolyTime linked U Q := by
  have first : ComputableInPolyTime firstExtra U N :=
    binary_add' (binary_mul' (const 5) unary_to_binary) (const 2)
  have second : ComputableInPolyTime secondExtra U N := binary_add' first (const 1)
  have indices : ComputableInPolyTime List.range U (encList N) :=
    ((map unary_to_binary).comp range).of_enc_eq (fun n => by simp [Function.comp_apply])
  have center : ComputableInPolyTime (fun p : Nat × Nat => blockName p.2 0) (encPair U N) N :=
    binary_add' (binary_add' (binary_mul' (const 5) (snd U N)) (const 2)) (const 0)
  have row : ComputableInPolyTime (fun p : Nat × Nat => connector p.1 p.2) (encPair U N) encTriple :=
    center.prod ((first.comp (fst U N)).prod (second.comp (fst U N)))
  have newRows := mapWithInput (f := connector) indices row
  exact (listAppend' combined_poly.fst' newRows).prod (const (encOut := E) (0,1))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
