import ResidualProbeSharedSeedPairCoverEliminateScope

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Scope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev S := encList Ns
private abbrev State := encPair N S
private abbrev SN := encPair S N

set_option maxHeartbeats 1350000

theorem names_poly : ComputableInPolyTime names S Ns := by
  have joined : ComputableInPolyTime (List.flatten (α := Nat)) S Ns := by
    simpa only [List.flatMap_id'] using
      (flatMapWithInput (f := fun (_ : Scopes) r => r) id' (snd S Ns))
  exact (AutarkyProfile.dedup_poly N).comp joined

private theorem uses_poly : ComputableInPolyTime
    (fun p : (Scopes × Nat) × List Nat => p.2.contains p.1.2) (encPair SN Ns) B :=
  contains (snd SN Ns) (fst SN Ns).snd'

private theorem touches_poly : ComputableInPolyTime (fun p : Scopes × Nat => touching p.1 p.2) SN S := by
  have raw := filterWithInput (test := fun (p : Scopes × Nat) (s : List Nat) => s.contains p.2) (fst S N) uses_poly
  exact raw.of_enc_eq (fun _ => rfl)

private theorem outside_poly : ComputableInPolyTime (fun p : Scopes × Nat => outside p.1 p.2) SN S := by
  have raw := filterWithInput (test := fun (p : Scopes × Nat) (s : List Nat) => !s.contains p.2)
    (fst S N) (bool_not.comp uses_poly)
  exact raw.of_enc_eq (fun _ => rfl)

theorem outsideTime : ComputableInPolyTime (fun p : Scopes × Nat => outside p.1 p.2) SN S := outside_poly

theorem boundary_poly : ComputableInPolyTime (fun p : Scopes × Nat => boundary p.1 p.2) SN Ns :=
  filterWithInput (test := fun (p : Scopes × Nat) v => v != p.2) (names_poly.comp touches_poly)
    (bool_not.comp (beq (snd SN N) (fst SN N).snd'))

attribute [local irreducible] boundary

theorem select_poly : ComputableInPolyTime (fun p : Nat × Scopes => select p.1 p.2) State (encOption N) := by
  let ctx := fst State N
  let v := snd State N
  have bs := boundary_poly.comp (ctx.snd'.prod v)
  have size := unary_to_binary.comp ((length_list N).comp bs)
  exact findWithInput (test := fun (p : Nat × Scopes) v => decide ((boundary p.2 v).length ≤ p.1))
    (names_poly.comp (snd N S)) (binary_le' size ctx.fst')

theorem advance_poly : ComputableInPolyTime (fun p : Nat × Scopes => advance p.1 p.2) State S := by
  let ctx := fst State N
  let v := snd State N
  let pair := ctx.snd'.prod v
  exact optionElimWithInput (body := fun (p : Nat × Scopes) v => boundary p.2 v :: outside p.2 v)
    select_poly (snd N S) (cons' (boundary_poly.comp pair) (outside_poly.comp pair))

private def growth (count bits : Nat) : Nat := 2*(count*(2*bits+1))+1

private theorem advance_bits (width : Nat) (ss : Scopes) (count bits : Nat)
    (small : (names ss).length ≤ count) (labels : ∀ x ∈ names ss, (N x).length ≤ bits) :
    (S (advance width ss)).length ≤ (S ss).length + growth count bits := by
  cases hit : select width ss with
  | none => simp [advance,hit]
  | some v =>
    have widthBound := ((boundary_nodup ss v).length_le_of_subset (boundary_inside ss v)).trans small
    have row : (Ns (boundary ss v)).length ≤ count*(2*bits+1) := (length_encList_le N (boundary ss v)
      (fun x hx => labels x (boundary_inside ss v hx))).trans (Nat.mul_le_mul_right _ widthBound)
    have addRow : (S (boundary ss v :: outside ss v)).length =
        2*(Ns (boundary ss v)).length+1+(S (outside ss v)).length := by
      simp only [length_encList,List.map_cons,List.sum_cons]
    have kept : (S (outside ss v)).length ≤ (S ss).length :=
      length_encList_sublist Ns List.filter_sublist
    rw [advance,hit,Option.elim_some,addRow,growth]
    omega

theorem advance_storage (width : Nat) (ss : Scopes) (count bits : Nat)
    (small : (names ss).length ≤ count) (labels : ∀ x ∈ names ss, (N x).length ≤ bits) :
    (S (advance width ss)).length ≤ (S ss).length + (2*(count*(2*bits+1))+1) :=
  advance_bits width ss count bits small labels

private def turn (p : Nat × Scopes) : Nat × Scopes := (p.1,advance p.1 p.2)

private theorem turn_iterate (i : Nat) (p : Nat × Scopes) :
    turn^[i] p = (p.1,(advance p.1)^[i] p.2) := by
  induction i with
  | zero => rfl
  | succ prior ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

theorem settle_poly : ComputableInPolyTime (fun p : Nat × Scopes => settle p.1 p.2) State S := by
  let namesTime := names_poly.comp (snd N S)
  let count := (length_list N).comp namesTime
  let tick : ComputableInPolyTime turn State State := (fst N S).prod advance_poly
  let delta (p : Nat × Scopes) := growth (names p.2).length (Ns (names p.2)).length
  let invariant (p : Nat × Scopes) (i : Nat) (s : Nat × Scopes) :=
    s.1 = p.1 ∧ names s.2 ⊆ names p.2 ∧ (S s.2).length ≤ (S p.2).length+i*delta p
  have labelBits := namesTime.polyBounded_length
  have rate : PolyBounded (fun p => (State p).length) delta :=
    ((PolyBounded.const 2).mul (count.polyBounded.mul
      (((PolyBounded.const 2).mul labelBits).add (.const 1)))).add (.const 1)
  have bound := PolyBounded.self.add (count.polyBounded.mul rate)
  have loop := (iterate_spec count id' tick invariant ?_ ?_ bound ?_).1
  · exact ((snd N S).comp loop).of_enc_eq (fun p => by rw [Function.comp_apply,turn_iterate]; rfl)
  · intro p
    exact ⟨rfl,fun _ h => h,by simp⟩
  · intro p i s _ ih
    obtain ⟨eq,into,size⟩ := ih
    have width := (List.nodup_dedup _).length_le_of_subset into
    have labels (x : Nat) (hx : x ∈ names s.2) : (N x).length ≤ (Ns (names p.2)).length :=
      length_le_encList_of_mem N (into hx)
    have grows := advance_bits s.1 s.2 _ _ width labels
    refine ⟨eq,fun _ h => into (advance_inside _ _ h),?_⟩
    change (S (advance s.1 s.2)).length ≤ (S p.2).length+(i+1)*delta p
    change (S (advance s.1 s.2)).length ≤ (S s.2).length + delta p at grows
    rw [Nat.succ_mul]
    exact (grows.trans (Nat.add_le_add_right size _)).trans_eq (Nat.add_assoc ..)
  · intro p i s hi hs
    obtain ⟨eq,_,body⟩ := hs
    rw [length_encPair,eq]
    have eqLen : (State p).length = 2*(N p.1).length+1+(S p.2).length := length_encPair ..
    rw [eqLen]
    exact (Nat.add_le_add_left body _).trans (by simp only [Nat.add_assoc]; gcongr)

attribute [local irreducible] settle

theorem ready_poly : ComputableInPolyTime (fun p : Nat × Scopes => ready p.1 p.2) State B := by
  have count := (length_list N).comp (names_poly.comp settle_poly)
  refine (unary_le' count (const 0)).of_enc_eq (fun p => ?_)
  have shape (xs : List Nat) : xs.isEmpty = decide (xs.length ≤ 0) := by cases xs <;> rfl
  exact congrArg encBool (shape _)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Scope
