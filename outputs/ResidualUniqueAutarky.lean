import ResidualAutarkyProfileBarrier
import ResidualAutarkyProfileRecovery

/-! Deduplicate signed clause lists before using frequency-based autarkies. -/
namespace CanonicalResidual.AutarkyProfile

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem dedup_eval (f : CNF Nat) (a : Nat → Bool) : CNF.eval a f.dedup = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,List.mem_dedup]

theorem dedup_threeSAT (f : CNF Nat) : f.dedup ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ f.dedup, r.length ≤ 3) ∧ CNF.Satisfiable f.dedup) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  simp only [List.mem_dedup,CNF.Satisfiable,dedup_eval]

theorem dedup_poly {A : Type} [DecidableEq A] (enc : A ↪ List Bool) :
    ComputableInPolyTime (List.dedup (α := A)) (encList enc) (encList enc) := by
  let step : List A → A → List A := fun acc a => if a ∈ acc then acc else a :: acc
  have folded : ComputableInPolyTime (fun xs : List A => xs.reverse.foldl step [])
      (encList enc) (encList enc) := by
    apply foldlWithInput_of_bounded_growth (encA := enc) (encL := encList enc) (encB := encList enc)
      (growth := fun xs => 2 * (encList enc xs).length + 1) (const [])
    · refine ⟨(show ComputableInPolyTime List.reverse (encList enc) (encList enc) from by fun_prop),
        ?_,inferInstance,inferInstance⟩
      exact (show ComputableInPolyTime (fun p : (List A × List A) × A => step p.1.2 p.2)
        (encPair (encPair (encList enc) (encList enc)) enc) (encList enc) from by unfold step; fun_prop)
    · refine ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
      intro xs acc a ha
      have hb := length_le_encList_of_mem enc (List.mem_reverse.mp ha)
      dsimp only [step]
      split
      · omega
      · simp only [encList_cons,List.length_append,length_frame]
        omega
  apply folded.of_enc_eq
  intro xs
  congr 1
  symm
  rw [← List.foldr_eq_foldl_reverse]
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.foldr_cons,ih,List.dedup_cons']

theorem uniqueRows_poly : ComputableInPolyTime (List.dedup (α := Clause Nat)) encCNF encCNF :=
  dedup_poly BatchBinary.encRow

def tryUnique (f : CNF Nat) : Option Bool := tryProfiles f.dedup

theorem tryUnique_poly : ComputableInPolyTime tryUnique encCNF (encOption encBool) :=
  tryProfiles_poly.comp uniqueRows_poly

theorem tryUnique_sound {f : CNF Nat} {b : Bool} (hit : tryUnique f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (tryProfiles_sound hit).trans (dedup_threeSAT f)

theorem repeated_dedup (f : CNF Nat) : (repeated f).dedup.Perm f.dedup :=
  List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _) |>.mpr
    (by intro r; simp only [List.mem_dedup,mem_repeated])

theorem unique_occurrences {f g : CNF Nat} (same : ∀ r : Clause Nat, r ∈ f ↔ r ∈ g)
    (l : Literal Nat) : occurrences f.dedup l = occurrences g.dedup l := by
  have p : f.dedup.Perm g.dedup :=
    (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).mpr (by
      intro r
      simpa only [List.mem_dedup] using same r)
  exact (p.filter (fun r => r.contains l)).length_eq

theorem prepare_padded_sublist_of_nodup (mask : Nat → Bool) (k : Nat) (f : CNF Nat)
    (nodup : (PolarityChange.formula mask (ScopePadding.autarkyPad k f)).Nodup) :
    (prepare (List.dedup (PolarityChange.formula mask (ScopePadding.autarkyPad k f)))).Sublist
      (PolarityChange.formula mask (f.relabel (ScopePadding.renamed (ScopePadding.autarkyCap k)))) := by
  rw [nodup.dedup]
  exact prepare_padded_sublist mask k f

theorem step_empty_of_no_candidates {f : CNF Nat} (each : ∀ o, greatest f o = []) : step f = f := by
  have empty : domains f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨o,_,used⟩ := List.mem_flatMap.mp hv
    simp [each o] at used
  unfold step
  rw [empty]
  apply List.filter_eq_self.mpr
  intro r _
  simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,
    List.toFinset_nil,Finset.notMem_empty,and_false,exists_false,not_false_eq_true]

theorem prepare_fixed_of_no_candidates {f : CNF Nat} (each : ∀ o, greatest f o = [])
    (cover : UniformAutarky.MonochromaticOccurrences f) : prepare f = f := by
  have stays : round f = f := by
    unfold round
    rw [step_empty_of_no_candidates each]
    exact UniformAutarky.prepare_of_fixed
      (UniformAutarky.fixed_of_monochromatic cover true) (UniformAutarky.fixed_of_monochromatic cover false)
  have fixed (steps : Nat) : round^[steps] f = f := by
    induction steps with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply',ih,stays]
  exact fixed _

end CanonicalResidual.AutarkyProfile

#print axioms CanonicalResidual.AutarkyProfile.tryUnique_poly
#print axioms CanonicalResidual.AutarkyProfile.tryUnique_sound
#print axioms CanonicalResidual.AutarkyProfile.unique_occurrences
