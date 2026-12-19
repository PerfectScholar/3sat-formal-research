import ResidualWideRelativeColourAssemble

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph)
open Entry.Exterior (Batch Ready)
open PhaseJoin
open AffineAbsorption (State)

namespace Packets
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (separate)
end Packets

set_option maxHeartbeats 1000000

theorem lift_bits (code : Nat ↪ Nat) (bits : Nat → Color → Bool) (outside : Nat → Bool) :
    ∃ a : Nat → Bool,(∀ v c,a (code (key v c)) = bits v c) ∧
      ∀ n,(¬ ∃ v c,n = code (key v c)) → a n = outside n := by
  classical
  let a (n : Nat) := if h : ∃ p : Nat × Color,n = code (key p.1 p.2) then bits h.choose.1 h.choose.2 else outside n
  refine ⟨a,?_,?_⟩
  · intro v c
    have found : ∃ p : Nat × Color,code (key v c) = code (key p.1 p.2) := ⟨(v,c),rfl⟩
    have pick := key_eq.mp (code.injective found.choose_spec)
    simp only [a,dite_eq_left found,← pick.1,← pick.2]
  · intro n absent
    have excluded : ¬ ∃ p : Nat × Color,n = code (key p.1 p.2) := fun ⟨p,h⟩ => absent ⟨p.1,p.2,h⟩
    exact dite_eq_right excluded

private theorem paritySum (code : Nat ↪ Nat) (v : Nat) (a : Nat → Bool) :
    (taggedEquation code v).Holds a ↔
      ([a (code (key v 0)),a (code (key v 1)),a (code (key v 2))] : List Bool).sum = true := Iff.rfl

private theorem flipped_odd (c : Color) (a b d : Bool) (even : ([a,b,d] : List Bool).sum ≠ true) :
    ([if 0 = c then !a else a,if 1 = c then !b else b,if 2 = c then !d else d] : List Bool).sum = true := by
  fin_cases c <;> cases a <;> cases b <;> cases d <;>
    simp [List.sum_cons,Bool.zero_eq_false,Bool.add_eq_xor] at even ⊢

theorem parity_board_extends_two (code : Nat ↪ Nat) (g : Graph) {held : Names} (small : held.length ≤ 2)
    (a : Nat → Bool) : ∃ w,(parityBoard code g).Holds w ∧ ∀ n ∈ held,w n = a n := by
  classical
  have free (v : Nat) : ∃ c : Color,code (key v c) ∉ held := by
    obtain ⟨c,off,_⟩ := shared_colour_survives code v v small
    exact ⟨c,off⟩
  choose pin off using free
  let bits (v : Nat) (c : Color) := if c = pin v ∧ ¬ (taggedEquation code v).Holds a then
    !a (code (key v c)) else a (code (key v c))
  obtain ⟨w,read,unused⟩ := lift_bits code bits a
  refine ⟨w,?_,?_⟩
  · intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    rw [paritySum,read v 0,read v 1,read v 2]
    by_cases good : (taggedEquation code v).Holds a
    · simpa only [bits,good,not_true_eq_false,and_false,ite_false] using (paritySum code v a).mp good
    · simp only [bits,good,not_false_eq_true,and_true]
      exact flipped_odd (pin v) _ _ _ (fun odd => good ((paritySum code v a).mpr odd))
  · intro n hn
    by_cases hit : ∃ v c,n = code (key v c)
    · obtain ⟨v,c,rfl⟩ := hit
      have other : c ≠ pin v := fun eq => off v (eq ▸ hn)
      simp [read,bits,other]
    · exact unused n hit

theorem parity_has_no_narrow_constraint {code : Nat ↪ Nat} {g : Graph} {e : AffineEquation Nat}
    (narrow : e.vars.length ≤ 2) (entailed : ∀ a,(parityBoard code g).Holds a → e.Holds a) (a : Nat → Bool) :
    e.Holds a := by
  obtain ⟨w,holds,agrees⟩ := parity_board_extends_two code g narrow a
  have valid := entailed w holds
  unfold AffineEquation.Holds at valid ⊢
  rwa [List.map_congr_left agrees] at valid

private theorem board_assignment (code : Nat ↪ Nat) (skip : Option Nat) :
    ∃ a : Nat → Bool,∀ v,(taggedEquation code v).Holds a ↔ skip ≠ some v := by
  let bits (v : Nat) (c : Color) : Bool := Decidable.decide (skip ≠ some v ∧ c = 0)
  obtain ⟨a,read,_⟩ := lift_bits code bits (fun _ => false)
  refine ⟨a,fun v => ?_⟩
  rw [paritySum,read v 0,read v 1,read v 2]
  simp [bits,Bool.zero_eq_false,Bool.add_eq_xor]

private theorem tagged_equation_injective (code : Nat ↪ Nat) : Function.Injective (taggedEquation code) := by
  intro u v eq
  have same : (scope u).map code = (scope v).map code := congrArg AffineEquation.vars eq
  have hit : code (key u 0) ∈ (scope v).map code := same ▸ List.mem_map_of_mem (in_scope u 0)
  obtain ⟨n,hn,name⟩ := List.mem_map.mp hit
  exact scope_disjoint (in_scope u 0) (code.injective name ▸ hn)

private theorem parity_basis_length {code : Nat ↪ Nat} {g : Graph} (unique : g.1.Nodup) :
    (AffineRelativeBasis.select [] (parityBoard code g)).length = g.1.length := by
  let board := parityBoard code g
  let basis := AffineRelativeBasis.select [] board
  have eqHolds (a : Nat → Bool) : basis.Holds a ↔ board.Holds a :=
    AffineRelativeBasis.select_exact [] board a (fun _ h => (List.not_mem_nil h).elim)
  have sub : board ⊆ basis := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    by_contra dropped
    obtain ⟨a,read⟩ := board_assignment code (some v)
    have chosen : basis.Holds a := by
      intro e he
      have used : e ∈ board := List.mem_reverse.mp ((AffineRelativeBasis.select_sublist [] board).subset he)
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
      apply (read w).mpr
      intro same
      exact dropped (Option.some.inj same ▸ he)
    exact (read v).mp ((eqHolds a).mp chosen _ (List.mem_map_of_mem hv)) rfl
  have lower := ((unique.map (tagged_equation_injective code)).length_le_of_subset sub)
  have upper := AffineRelativeBasis.select_length [] board
  exact Nat.le_antisymm (by simpa [board,parityBoard] using upper) (by simpa [basis,board,parityBoard] using lower)

theorem parity_board_rank_lower {code : Nat ↪ Nat} {g : Graph} (unique : g.1.Nodup)
    {rows : XORSAT.System} (exact_ : ∀ a,rows.Holds a ↔ (parityBoard code g).Holds a) :
    g.1.length ≤ rows.length := by
  obtain ⟨a,fit⟩ := board_assignment code none
  have live : XORSAT.Satisfiable (parityBoard code g ++ []) := by
    rw [List.append_nil]
    refine ⟨a,fun e he => ?_⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    exact (fit v).mpr (by simp)
  rw [← parity_basis_length (code := code) unique]
  exact AffineRelativeBasis.select_minimal [] (parityBoard code g) rows live (fun w _ => exact_ w)

theorem assembled_rank_lower {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) : g.1.length ≤ s.1.length :=
  parity_board_rank_lower good.vertices_unique (assembled_board_exact ready reports hit)

theorem assembled_project_uses_no_hidden {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) : AffineAbsorption.hidden (s,[]) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro n hn h
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp hn
  obtain ⟨v,hv',within⟩ := assembled_affine_scoped ready reports hit he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (within hv)
  obtain ⟨c,rfl⟩ := scope_mem.mp hx
  have inExterior : code (key v c) ∈ batch.1.vars := by
    rw [reports.frame,CNF.vars_relabel]
    exact List.mem_map_of_mem (CNF.mem_distinctVars.mp (keys_in_exterior good hv' c))
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp inExterior
  have live : code (key v c) ∈ s.2.vars := CNF.mem_vars.mpr ⟨r,assembled_exterior_subset hit hr,bit,hl⟩
  simp at h
  exact h live

theorem assembled_project_board_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) (a : Nat → Bool) :
    (AffineRelativeBasis.project s).1.Holds a ↔ (parityBoard code g).Holds a := by
  change (AffineRows.project s.1 (AffineAbsorption.hidden (s,[]))).Holds a ↔ _
  rw [assembled_project_uses_no_hidden good ready reports hit,AffineRows.project_exact]
  refine ⟨fun ⟨w,agrees,hs⟩ => ?_,fun ha => ⟨a,fun _ _ => rfl,(assembled_board_exact ready reports hit a).mpr ha⟩⟩
  have same : w = a := funext (fun n => agrees n List.not_mem_nil)
  exact (assembled_board_exact ready reports hit a).mp (same ▸ hs)

theorem separate_preserves_colour_board {code : Nat ↪ Nat} {g : Graph} {s : State}
    (exact_ : ∀ a,s.1.Holds a ↔ (parityBoard code g).Holds a) (a : Nat → Bool) :
    (Packets.separate s).1.Holds a ↔ (parityBoard code g).Holds a := by
  refine Iff.trans ?_ (exact_ a)
  unfold CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.separate
  dsimp only
  apply AffineRelativeBasis.select_exact
  intro e he
  have sub := AffineRelativeBasis.select_sublist [] (AffineWidthTwo.consequences s.1)
  have known : e ∈ AffineWidthTwo.consequences s.1 := List.mem_reverse.mp (sub.subset he)
  apply parity_has_no_narrow_constraint (code := code) (g := g) (AffineWidthTwo.consequences_narrow _ _ known) _ a
  exact fun w hw => AffineWidthTwo.consequences_sound ((exact_ w).mpr hw) e known

theorem separate_colour_board_count {code : Nat ↪ Nat} {g : Graph} {s : State} (unique : g.1.Nodup)
    (exact_ : ∀ a,s.1.Holds a ↔ (parityBoard code g).Holds a) :
    (Packets.separate s).1.length = g.1.length := by
  apply Nat.le_antisymm _ (parity_board_rank_lower unique (separate_preserves_colour_board exact_))
  unfold CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.separate
  dsimp only
  rw [← show (parityBoard code g).length = g.1.length from List.length_map _]
  apply AffineRelativeBasis.select_minimal
  · obtain ⟨a,fit⟩ := board_assignment code none
    have board : (parityBoard code g).Holds a := by
      intro e he
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      exact (fit v).mpr (by simp)
    have satisfies := (exact_ a).mpr board
    refine ⟨a,(AffineRelativeBasis.holds_append _ _ a).mpr ⟨satisfies,?_⟩⟩
    intro e he
    have known : e ∈ AffineWidthTwo.consequences s.1 :=
      List.mem_reverse.mp ((AffineRelativeBasis.select_sublist [] (AffineWidthTwo.consequences s.1)).subset he)
    exact AffineWidthTwo.consequences_sound satisfies e known
  · exact fun a _ => (exact_ a).symm

theorem assembled_compressed_rank_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) : (Packets.separate (AffineRelativeBasis.project s)).1.length = g.1.length :=
  separate_colour_board_count good.vertices_unique (assembled_project_board_exact good ready reports hit)

theorem assembled_compressed_rank_lower {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) : g.1.length ≤ (Packets.separate (AffineRelativeBasis.project s)).1.length :=
  (assembled_compressed_rank_exact good ready reports hit).ge

theorem assembled_compressed_budget_iff {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) (k : Nat) :
    (AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project s))).isSome = true ↔
      g.1.length ≤ k := by
  have thin : ∀ r ∈ (Packets.separate (AffineRelativeBasis.project s)).2,r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with old | added
    · exact assembled_binary ready hit r old
    · exact AffineWidthTwo.asCNF_width _ r added
  rw [AffineRelativeBasis.solveBudget_domain,assembled_compressed_rank_exact good ready reports hit]
  exact and_iff_left thin

theorem assembled_budget_rejects {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {s : State} {k : Nat}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch)
    (hit : Entry.assemble batch = some s) (small : k < g.1.length) :
    AffineRelativeBasis.solveBudget k s = none ∧
      AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project s)) = none := by
  have tooMany (t : State) (width : k < t.1.length) : AffineRelativeBasis.solveBudget k t = none := by
    cases h : AffineRelativeBasis.solveBudget k t with
    | none => rfl
    | some b =>
      have guard := (AffineRelativeBasis.solveBudget_domain k t).mp (by simp [h])
      omega
  exact ⟨tooMany s (small.trans_le (assembled_rank_lower good ready reports hit)),
    tooMany _ (small.trans_le (assembled_compressed_rank_lower good ready reports hit))⟩

namespace CNFInput

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

theorem raw_assembly_preserves_affine_rank {g : Graph} (good : Frame g) {batch : Batch}
    (hit : LocalRank.Tables.collect 4 8 (compiled g) = some batch) :
    ∃ s, Entry.assemble batch = some s ∧ (∀ a,s.1.Holds a ↔ (parityBoard visibleNames g).Holds a) ∧
      g.1.length ≤ (Packets.separate (AffineRelativeBasis.project s)).1.length := by
  have ready := (LocalRank.Tables.collect_spec hit).1
  have data := raw_collected_reports good hit
  obtain ⟨s,assembled⟩ := colour_assemble_total good ready data
  exact ⟨s,assembled,assembled_board_exact ready data assembled,
    assembled_compressed_rank_lower good ready data assembled⟩

theorem observed_assembly_preserves_affine_rank (f : CNF Nat) :
    ∃ s, Entry.assemble (observedRaw f) = some s ∧
      ((attackGraph f).1).length ≤ (Packets.separate (AffineRelativeBasis.project s)).1.length := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  obtain ⟨s,assembled,_,rank⟩ := raw_assembly_preserves_affine_rank (attack_graph_frame f) hit
  exact ⟨s,assembled,rank⟩

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
