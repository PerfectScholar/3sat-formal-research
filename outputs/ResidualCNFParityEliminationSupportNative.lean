import ResidualCNFParityEliminationSupport

/-! Charge the compiled support table against the encoded definition vocabulary. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encSupportNames := encList encNat
abbrev encSupportRow := encPair encNat encSupportNames
abbrev encSupportTable := encList encSupportRow

def definitionNames (defs : List Binding) : List Nat :=
  defs.flatMap fun d => [d.1,d.2.1,d.2.2]

theorem definitionNames_poly : ComputableInPolyTime definitionNames encDefinitions encSupportNames := by
  let d := snd encBool encBinding
  exact flatMapWith (encA := encBinding) (encB := encNat)
    (cons' d.fst' (cons' d.snd'.fst' (cons' d.snd'.snd' (const [])))) (const true) id'

theorem forwardOrder_poly : ComputableInPolyTime forwardOrder encDefinitions encDefinitions := by
  have reverse : ComputableInPolyTime List.reverse encDefinitions encDefinitions := by fun_prop
  exact reverse.comp reverseOrder_poly

theorem supportAt_poly : ComputableInPolyTime (fun p : SupportTable × Nat => supportAt p.1 p.2)
    (encPair encSupportTable encNat) encSupportNames := by
  let input := encPair encSupportTable encNat
  let q := fst input encSupportRow
  let r := snd input encSupportRow
  let v := snd encSupportTable encNat
  have matchKey := decide_eq' r.fst' q.snd'
  have found := findWithInput (test := fun (p : SupportTable × Nat) (row : Nat × List Nat) => row.1 == p.2)
    (fst encSupportTable encNat) (matchKey.of_enc_eq (fun _ => by
      apply congrArg (fun b => encBool b)
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq]))
  exact optionElimWithInput (body := fun (_ : SupportTable × Nat) (r : Nat × List Nat) => r.2)
    found (cons' v (const [])) r.snd'

theorem supportXor_poly : ComputableInPolyTime (fun p : List Nat × List Nat => supportXor p.1 p.2)
    (encPair encSupportNames encSupportNames) encSupportNames := by
  let left := fst encSupportNames encSupportNames
  let right := snd encSupportNames encSupportNames
  let names := fst encSupportNames encNat
  let v := snd encSupportNames encNat
  have keep := bool_not.comp (contains names v)
  exact listAppend' (filterWith keep right left) (filterWith keep left right)

set_option maxHeartbeats 650000 in
theorem supportStep_poly : ComputableInPolyTime (fun p : SupportTable × Binding => supportStep p.1 p.2)
    (encPair encSupportTable encBinding) encSupportTable := by
  let t := fst encSupportTable encBinding
  let d := snd encSupportTable encBinding
  have left := supportAt_poly.comp (t.prod d.snd'.fst')
  have right := supportAt_poly.comp (t.prod d.snd'.snd')
  exact cons' (d.fst'.prod (supportXor_poly.comp (left.prod right))) t

private def SupportBound (defs : List Binding) (consumed : List Binding) (table : SupportTable) : Prop :=
  table.length ≤ consumed.length ∧
    ∀ r ∈ table, r.1 ∈ definitionNames defs ∧ r.2.Nodup ∧ r.2 ⊆ definitionNames defs

private theorem supportAt_bound {defs consumed table} (inv : SupportBound defs consumed table)
    {v : Nat} (inNames : v ∈ definitionNames defs) :
    (supportAt table v).Nodup ∧ supportAt table v ⊆ definitionNames defs := by
  unfold supportAt
  cases found : table.find? (fun row => row.1 == v) with
  | none =>
    exact ⟨List.nodup_singleton _,fun _ used => (List.mem_singleton.mp used).symm ▸ inNames⟩
  | some row => exact (inv.2 row (List.mem_of_find?_eq_some found)).2

private theorem supportBound_extend {defs consumed table d}
    (portion : consumed ++ [d] <+: forwardOrder defs) (inv : SupportBound defs consumed table) :
    SupportBound defs (consumed ++ [d]) (supportStep table d) := by
  have present : d ∈ defs := (mem_forwardOrder defs d).mp (portion.subset (by simp))
  have key : d.1 ∈ definitionNames defs := List.mem_flatMap.mpr ⟨d,present,by simp⟩
  have left : d.2.1 ∈ definitionNames defs := List.mem_flatMap.mpr ⟨d,present,by simp⟩
  have right : d.2.2 ∈ definitionNames defs := List.mem_flatMap.mpr ⟨d,present,by simp⟩
  have l := supportAt_bound inv left
  have r := supportAt_bound inv right
  refine ⟨by simpa [supportStep] using inv.1,?_⟩
  intro row used
  rcases List.mem_cons.mp used with rfl | old
  · exact ⟨key,supportXor_nodup l.1 r.1,supportXor_subset l.2 r.2⟩
  · exact inv.2 row old

private theorem name_bits {v : Nat} {xs : List Nat} (used : v ∈ xs) :
    (encNat v).length ≤ (encSupportNames xs).length := by
  have sub := length_encList_sublist encNat (List.singleton_sublist.mpr used)
  simp only [encList_cons,List.length_append,length_frame,encList_nil,List.length_nil,Nat.add_zero] at sub
  change _ ≤ (encList encNat xs).length
  omega

private theorem row_bits {names : List Nat} {row : Nat × List Nat}
    (key : row.1 ∈ names) (distinct : row.2.Nodup) (scope : row.2 ⊆ names) :
    (encSupportRow row).length ≤
      2*(encSupportNames names).length+1+(encSupportNames names).length*(2*(encSupportNames names).length+1) := by
  have members : row.2.toFinset ⊆ names.toFinset :=
    fun _ used => List.mem_toFinset.mpr (scope (List.mem_toFinset.mp used))
  have count := (Finset.card_le_card members).trans (List.toFinset_card_le names)
  rw [List.toFinset_card_of_nodup distinct] at count
  have encoded : names.length ≤ (encSupportNames names).length :=
    SizedListEncoding.length_le (encA := encNat) (encL := encSupportNames) names
  have supportSize := (length_encList_le encNat row.2 (fun _ h => name_bits (scope h))).trans
    (Nat.mul_le_mul_right _ (count.trans encoded))
  have label := name_bits key
  change (encSupportNames row.2).length ≤
    (encSupportNames names).length*(2*(encSupportNames names).length+1) at supportSize
  rw [length_encPair]
  omega

private def tableBudget (defs : List Binding) : Nat :=
  let v := (encSupportNames (definitionNames defs)).length
  (encDefinitions defs).length * (2*(2*v+1+v*(2*v+1))+1)

private theorem supportBound_bits {defs consumed table} (portion : consumed <+: forwardOrder defs)
    (inv : SupportBound defs consumed table) : (encSupportTable table).length ≤ tableBudget defs := by
  have count := inv.1.trans portion.length_le
  have perm : (forwardOrder defs).Perm defs :=
    (List.reverse_perm _).trans (List.perm_insertionSort _ _)
  rw [perm.length_eq] at count
  have defsBits : defs.length ≤ (encDefinitions defs).length :=
    SizedListEncoding.length_le (encA := encBinding) (encL := encDefinitions) defs
  have bits := length_encList_le encSupportRow table (fun row used =>
    row_bits (inv.2 row used).1 (inv.2 row used).2.1 (inv.2 row used).2.2)
  exact bits.trans (Nat.mul_le_mul_right _ (count.trans defsBits))

set_option maxHeartbeats 850000 in
theorem compileSupports_poly : ComputableInPolyTime compileSupports encDefinitions encSupportTable := by
  have v := definitionNames_poly.polyBounded_length
  have frame := ((PolyBounded.const 2).mul v).add (PolyBounded.const 1)
  have element := frame.add (v.mul frame)
  have budget : PolyBounded (fun defs => (encDefinitions defs).length) tableBudget :=
    PolyBounded.self.mul (((PolyBounded.const 2).mul element).add (PolyBounded.const 1))
  exact (foldl_spec forwardOrder_poly (const []) supportStep_poly SupportBound
    (by intro defs; exact ⟨by simp,by simp⟩)
    (fun _ _ _ _ => supportBound_extend) budget (fun _ _ _ => supportBound_bits)).1

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.compileSupports_poly
