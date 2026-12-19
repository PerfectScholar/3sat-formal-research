import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsBinary
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsConnectedNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Merge (connected)
open SignedSharing (Distinct)

theorem joined_distinct {q : Query} (clean : Distinct q.1) : Distinct (Ports.joined q).1 := by
  intro r listed
  rcases List.mem_append.mp listed with pre | extra
  · rcases List.mem_append.mp pre with original | wires
    · obtain ⟨t,used,rfl⟩ := List.mem_map.mp original
      have nd := clean t used
      have inj : Function.Injective Ports.shifted := by
        intro x y h
        unfold Ports.shifted at h
        omega
      exact nd.map inj
    · simp only [Ports.wire,List.mem_cons,List.not_mem_nil,or_false] at wires
      rcases wires with rfl | rfl | rfl | rfl <;> simp [List.nodup_cons,Ports.shifted]
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp extra
    simp [Ports.tether,List.nodup_cons,Ports.shifted]

theorem joined_separate (q : Query) :
    ∀ t ∈ (Ports.joined q).1, ¬ ((Ports.joined q).2.1 ∈ Pivot.rowNames t ∧
      (Ports.joined q).2.2 ∈ Pivot.rowNames t) := by
  have lifted : ∀ v, 4 ≤ Ports.shifted v := by intro; unfold Ports.shifted; omega
  intro t present both
  change (2 : Nat) ∈ Pivot.rowNames t ∧ (3 : Nat) ∈ Pivot.rowNames t at both
  rcases List.mem_append.mp present with base | leaves
  · rcases List.mem_append.mp base with original | wires
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp original
      have x := lifted r.1
      have y := lifted r.2.1
      have z := lifted r.2.2
      simp only [Pivot.rowNames,Pivot.rename,List.mem_cons,List.not_mem_nil,or_false] at both
      omega
    · simp only [Ports.wire,List.mem_cons,List.not_mem_nil,or_false] at wires
      have x := lifted q.2.1
      have y := lifted q.2.2
      rcases wires with rfl | rfl | rfl | rfl <;>
        simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at both <;> omega
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp leaves
    have h := lifted v
    simp only [Ports.tether,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at both
    omega

theorem joined_saturated_empty {q : Query} (clean : Distinct q.1) : saturated (Ports.joined q) = [] := by
  apply saturated_empty
  apply advance_empty (separate := joined_separate q)
  intro t live eq
  have d := joined_distinct clean t live
  simp [eq] at d

private theorem absentColour {q : Query} {x : Nat} (a : q.2.1 ≠ x) (b : q.2.2 ≠ x) :
    colour (q,[]) x = none := by
  simp only [colour,empty_connected,ite_eq_right a,ite_eq_right b]

theorem joined_wide_empty (q : Query) : narrow (compile (Ports.joined q,[])) = false := by
  let input := Ports.joined q
  let v := Ports.shifted q.2.1
  let t := Ports.tether q.2.1
  have large : 4 ≤ v := by dsimp [v,Ports.shifted]; omega
  have inInput : t ∈ input.1 :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_cons_self (a := q.2.1)))
  have no : implied (input,[]) t = false := by
    apply Bool.eq_false_iff.mpr
    change ¬ (connected [] 1 0 || connected [] 1 v) = true
    rw [Bool.or_eq_true,empty_connected,empty_connected]
    omega
  have c₁ : colour (input,[]) 1 = none := absentColour (by change (2 : Nat) ≠ 1; decide)
    (by change (3 : Nat) ≠ 1; decide)
  have c₀ : colour (input,[]) 0 = none := absentColour (by change (2 : Nat) ≠ 0; decide)
    (by change (3 : Nat) ≠ 0; decide)
  have cv : colour (input,[]) v = none := absentColour (by change (2 : Nat) ≠ v; omega)
    (by change (3 : Nat) ≠ v; omega)
  have untouched : rowResidual (input,[]) t = rowCNF t := by
    rw [rowResidual,ite_eq_right (by rw [no]; decide : ¬ implied (input,[]) t = true)]
    change (rowCNF (1,0,v)).flatMap (clauseResidual (input,[])) = rowCNF (1,0,v)
    simp [rowCNF,clauseResidual,c₁,c₀,cv]
  let wide : Clause Nat := [(1,false),(0,true),(v,true)]
  have exp : wide ∈ rowResidual (input,[]) t := by
    rw [untouched]
    exact List.mem_cons_self
  have listed : wide ∈ compile (input,[]) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,inInput,exp⟩)
  apply Bool.eq_false_iff.mpr
  intro claim
  have width := narrow_exact.mp claim wide listed
  change 3 ≤ 2 at width
  omega

theorem joined_declines {q : Query} (clean : Distinct q.1) : decide (Ports.joined q) = none := by
  have off : ¬ connected [] (Ports.joined q).2.1 (Ports.joined q).2.2 = true := by
    rw [empty_connected]
    change ¬ (2 : Nat) = 3
    decide
  simp only [decide,joined_saturated_empty clean,ite_eq_right off,joined_wide_empty,Bool.false_eq_true,ite_false]

def stalledImage (f : CNF Nat) : Query := Ports.joined (queryOf f)

theorem image_distinct (f : CNF Nat) : Distinct (stalledImage f).1 := by
  apply joined_distinct
  unfold queryOf
  split
  · rename_i good
    exact SignedSharing.plant_distinct ((EUThreeSAT.syntaxCheck_iff f).mp good)
  · simp [Distinct]

theorem image_empty (f : CNF Nat) : saturated (stalledImage f) = [] := by
  apply joined_saturated_empty
  unfold queryOf
  split
  · rename_i good
    exact SignedSharing.plant_distinct ((EUThreeSAT.syntaxCheck_iff f).mp good)
  · simp [Distinct]

theorem image_missing_equality (f : CNF Nat) :
    (∀ b,SignedSharing.Source (stalledImage f).1 b → b 2 = b (Ports.shifted (queryOf f).2.1)) ∧
    connected (saturated (stalledImage f)) 2 (Ports.shifted (queryOf f).2.1) = false := by
  let q := queryOf f
  let x := Ports.shifted q.2.1
  constructor
  · intro b source
    have h : (2,x,0) ∈ (stalledImage f).1 := List.mem_append_left _
      (List.mem_append_right _ (by simp [Ports.wire,x,q]))
    have g : (x,2,0) ∈ (stalledImage f).1 := List.mem_append_left _
      (List.mem_append_right _ (by simp [Ports.wire,x,q]))
    exact Ports.wire_eq (source _ h) (source _ g)
  · rw [image_empty]
    apply Bool.eq_false_iff.mpr
    intro linked
    have equal : (2 : Nat) = x := (empty_connected 2 x).mp linked
    dsimp [x,Ports.shifted] at equal
    omega

theorem image_declines (f : CNF Nat) : decide (stalledImage f) = none := by
  have off : ¬ connected [] (stalledImage f).2.1 (stalledImage f).2.2 = true := by
    rw [empty_connected]
    change ¬ (2 : Nat) = 3
    decide
  simp only [decide,image_empty,ite_eq_right off,show compile (stalledImage f,[]) =
    compile (Ports.joined (queryOf f),[]) from rfl,joined_wide_empty,Bool.false_eq_true,ite_false]

theorem image_one_part (f : CNF Nat) : Ports.parts (stalledImage f).1 (stalledImage f).2 =
    [Ports.interiorNames (stalledImage f).1 (stalledImage f).2] := Ports.joined_single_part _

theorem image_exact (f : CNF Nat) : Pinned (stalledImage f) ↔ f ∈ NAEEUThreeSAT :=
  (Ports.joined_pinned (queryOf f)).trans (queryOf_exact f)

theorem image_poly : ComputableInPolyTime stalledImage encCNF encQuery :=
  (Ports.joined_poly.comp queryOf_poly).of_enc_eq (fun _ => rfl)

def StalledPinned : Set Query := {q | decide q = none ∧ Pinned q}

theorem stalled_reduction : PolyTimeReducible encCNF encQuery NAEEUThreeSAT StalledPinned :=
  ⟨stalledImage,image_poly,fun f => by
    change (f ∈ NAEEUThreeSAT) ↔ decide (stalledImage f) = none ∧ Pinned (stalledImage f)
    simp [image_declines,image_exact]⟩

theorem stalled_npHard : NPHard encQuery StalledPinned :=
  NAEEUThreeSAT_npComplete.2.trans stalled_reduction

theorem P_eq_NP_of_stalled_solver (solve : Query → Bool)
    (native : ComputableInPolyTime solve encQuery encBool)
    (spec : ∀ q,decide q = none → (solve q = true ↔ Pinned q)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  have inP : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨solve ∘ stalledImage,native.comp image_poly,fun f => ?_⟩
    exact (image_exact f).symm.trans (spec _ (image_declines f)).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors
