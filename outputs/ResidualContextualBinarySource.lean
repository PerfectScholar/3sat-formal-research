import ResidualContextualBinaryLocal

namespace CanonicalResidual.ContextualBinaryPivot

open Cslib.Logic.PL
open SupportBlindReduction (Labels copy pad source buildMain main wires linksAt slot)

private def signAt (f : CNF Nat) (i : Fin f.length) (j : Fin 3) : Bool :=
  ((slot f i j).map Prod.snd).getD true

private def positivePads (f : CNF Nat) : Labels f.length Nat → Bool
  | .inl _ => false
  | .inr (.inl (i,j)) => signAt f i j
  | .inr (.inr _) => true

private def pinMask (i : Fin 8) : Nat := ([0,0,0,2,0,76,128,80] : List Nat).get i

private theorem pins_spare (v : Fin 8) : Spare DistinctSupportPins.pins v (fun i => (pinMask v).testBit i.val) := by
  have check : ∀ v : Fin 8, (DistinctSupportPins.pins.all fun r =>
      !(r.any fun l => l.1 == v) || (r.any fun l => decide (l.1 ≠ v ∧ (pinMask v).testBit l.1.val = l.2))) = true := by
    decide +kernel
  intro r hr atV
  obtain ⟨l,hl,same⟩ := atV
  have touch : (r.any fun l => l.1 == v) = true := List.any_eq_true.mpr ⟨l,hl,beq_iff_eq.mpr same⟩
  have hit := List.all_eq_true.mp (check v) r hr
  rw [touch] at hit
  simp only [Bool.not_true,Bool.false_or] at hit
  obtain ⟨l,hl,good⟩ := List.any_eq_true.mp hit
  exact ⟨l,hl,of_decide_eq_true good⟩

private theorem main_literal (f : CNF Nat) (i : Fin f.length) (j : Fin 3) :
    (copy i j,signAt f i j) ∈ buildMain f i := by
  fin_cases j <;> simp [buildMain,signAt]

private theorem normal_main (f : CNF Nat) (v : Labels f.length Nat) (i : Fin f.length) :
    ∃ l ∈ buildMain f i, l.1 ≠ v ∧ positivePads f l.1 = l.2 := by
  by_cases same : copy i 0 = v
  · refine ⟨(copy i 1,signAt f i 1),main_literal f i 1,?_,rfl⟩
    rw [← same]
    simp [copy]
  · exact ⟨(copy i 0,signAt f i 0),main_literal f i 0,same,rfl⟩

private theorem wire_positive_pad {m : Nat} {i : Fin m} {j : Fin 3} {l : Option (Literal Nat)}
    {r : Clause (Labels m Nat)} (hr : r ∈ linksAt i j l) : ∃ k : Fin 8, (pad k,true) ∈ r := by
  cases l with
  | none => simp only [linksAt,List.mem_singleton] at hr; subst r; exact ⟨3,by simp⟩
  | some l =>
    simp only [linksAt,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨3,by simp⟩
    · exact ⟨4,by simp⟩

private theorem wire_negative_name {m : Nat} {i : Fin m} {j : Fin 3} {l : Option (Literal Nat)}
    {r : Clause (Labels m Nat)} (hr : r ∈ linksAt i j l) : (copy i j,false) ∈ r ∨ ∃ u, (source u,false) ∈ r := by
  cases l with
  | none => simp only [linksAt,List.mem_singleton] at hr; subst r; exact Or.inl (by simp)
  | some l =>
    simp only [linksAt,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨l.1,by simp⟩

private theorem wire_rows {f : CNF Nat} {r : Clause (Labels f.length Nat)} (hr : r ∈ wires f) :
    ∃ i : Fin f.length, ∃ j : Fin 3, r ∈ linksAt i j (slot f i j) := by
  obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp hr
  obtain ⟨j,_,seen⟩ := List.mem_flatMap.mp hj
  exact ⟨i,j,seen⟩

private theorem encoded_normal_spare (f : CNF Nat) (v : Labels f.length Nat) (notPad : ∀ i, pad i ≠ v) :
    Spare (SupportBlindReduction.encoded f) v (positivePads f) := by
  intro r hr incident
  rcases List.mem_append.mp hr with rows | pins
  · rcases List.mem_append.mp rows with hmain | hwires
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmain
      exact normal_main f v i
    · obtain ⟨i,j,hr⟩ := wire_rows hwires
      obtain ⟨k,hit⟩ := wire_positive_pad hr
      exact ⟨(pad k,true),hit,notPad k,rfl⟩
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp pins
    obtain ⟨l,hl,same⟩ := incident
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
    exact (notPad x.1 same).elim

private def pinValues {m : Nat} (v : Fin 8) : Labels m Nat → Bool
  | .inr (.inr i) => (pinMask v).testBit i.val
  | _ => false

private theorem pad_inj (m : Nat) : Function.Injective (pad (m := m) (V := Nat)) := by
  intro i j h
  simpa [pad] using h

private theorem encoded_pad_spare (f : CNF Nat) (v : Fin 8) :
    Spare (SupportBlindReduction.encoded f) (pad v) (pinValues v) := by
  intro r hr incident
  rcases List.mem_append.mp hr with rows | pins
  · rcases List.mem_append.mp rows with hmain | hwires
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmain
      obtain ⟨l,hl,same⟩ := incident
      simp only [buildMain,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [copy,pad] at same
    · obtain ⟨i,j,hr⟩ := wire_rows hwires
      rcases wire_negative_name hr with hit | ⟨u,hit⟩
      · exact ⟨(copy i j,false),hit,by simp [copy,pad],rfl⟩
      · exact ⟨(source u,false),hit,by simp [source,pad],rfl⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp pins
    obtain ⟨x,hx,apart,hit⟩ := pins_spare v s hs ((incident_relabel (pad_inj _)).mp incident)
    exact ⟨(pad x.1,x.2),List.mem_map_of_mem hx,fun eq => apart (pad_inj _ eq),hit⟩

theorem encoded_spare (f : CNF Nat) : SpareAtEachName (SupportBlindReduction.encoded f) := by
  intro v
  rcases v with u | (⟨i,j⟩ | k)
  · exact ⟨positivePads f,encoded_normal_spare f _ (by simp [pad])⟩
  · exact ⟨positivePads f,encoded_normal_spare f _ (by simp [pad])⟩
  · exact ⟨pinValues k,encoded_pad_spare f k⟩

theorem reduction_spare (f : CNF Nat) : SpareAtEachName (SupportBlindReduction.reduceThreeSAT f) := by
  have native (g : CNF Nat) : SpareAtEachName (SupportBlindReduction.native g) := by
    rw [SupportBlindReduction.relabel_native]
    exact spare_relabel (encoded_spare g) SupportBlindReduction.natLabel_injective
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> apply native

end CanonicalResidual.ContextualBinaryPivot

#print axioms CanonicalResidual.ContextualBinaryPivot.reduction_spare
