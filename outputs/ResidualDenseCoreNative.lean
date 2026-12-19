import ResidualDenseCoreFixed
import ResidualDenseCoreRelation
import ResidualSignedAttachmentsNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision

/-! The dense fixed-point reduction uses binary names and polynomially many links. -/
namespace CanonicalResidual.DenseCore

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (DistinctThree)
open SignedAttachments (attach attach_poly)

private abbrev encNames := encList encNat
private abbrev encPairNames := encPair encNat encNat

theorem links_length (ns : List Nat) : (links ns).length ≤ ns.length * ns.length := by
  have work (todo : List Nat) :
      (todo.flatMap fun u => (ns.filter fun v => decide (u < v)).map (link u)).length ≤
        todo.length * ns.length := by
    induction todo with
    | nil => simp
    | cons u more ih =>
      have head := List.length_filter_le (l := ns) (fun v => decide (u < v))
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul]
      omega
  exact work ns

theorem complete_clause_bound (f : CNF Nat) :
    (complete f).length ≤ (attach f).length + (attach f).distinctVars.length ^ 2 := by
  have coreLength : (core f).length = (attach f).length := by
    simp [core,CNF.relabel,PolarityChange.formula]
  unfold complete
  have only := (List.dedup_sublist (core f ++ links (attach f).distinctVars)).length_le
  rw [List.length_append,coreLength] at only
  exact only.trans (Nat.add_le_add_left (by simpa [pow_two] using links_length (attach f).distinctVars) _)

private theorem shift_poly : ComputableInPolyTime shift encNat encNat :=
  binary_add' id' (const 1)

private theorem flip_poly : ComputableInPolyTime flip encNat encBool := by
  have rem := binary_mod.comp (id'.prod (const 6))
  exact (beq rem (const 0)).of_enc_eq (fun v => by
    by_cases h : v%6 = 0 <;> simp [flip,h])

private theorem pairSign_poly :
    ComputableInPolyTime (fun p : Nat × Nat => pairSign p.1 p.2) encPairNames encBool := by
  let u := fst encNat encNat
  let v := snd encNat encNat
  have quotient : ComputableInPolyTime (fun w : Nat => w / 6) encNat encNat :=
    binary_div.comp (id'.prod (const 6))
  have eq := beq (quotient.comp u) (quotient.comp v)
  have mark := bool_or' (flip_poly.comp u) (flip_poly.comp v)
  exact (bool_not.comp (bool_and' eq mark)).of_enc_eq (fun p => by
    by_cases h : p.1/6 = p.2/6 <;> simp [pairSign,h])

private theorem link_poly :
    ComputableInPolyTime (fun p : Nat × Nat => link p.1 p.2) encPairNames BatchBinary.encRow := by
  let u := fst encNat encNat
  let v := snd encNat encNat
  have small : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) encPairNames encNat := by
    apply ((binary_le' u v).ite u v).of_enc_eq
    intro p
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
  have large : ComputableInPolyTime (fun p : Nat × Nat => max p.1 p.2) encPairNames encNat := by
    apply ((binary_le' u v).ite v u).of_enc_eq
    intro p
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h,max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))]
  exact cons' ((const 0).prod pairSign_poly)
    (cons' ((shift_poly.comp small).prod pairSign_poly)
      (cons' ((shift_poly.comp large).prod pairSign_poly) (const [])))

set_option maxHeartbeats 800000 in
private theorem links_poly : ComputableInPolyTime links encNames encCNF := by
  let context := encPair encNames encNat
  let pair := encPair context encNat
  let u := (fst context encNat).snd'
  let v := snd context encNat
  have chosen : ComputableInPolyTime (fun p : List Nat × Nat => p.1.filter (fun w => decide (p.2 < w)))
      context encNames :=
    filterWithInput (test := fun (p : List Nat × Nat) w => decide (p.2 < w))
      (fst encNames encNat) (binary_lt' u v)
  have ends : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => (p.1.2,p.2)) pair encPairNames :=
    u.prod v
  have row : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => link p.1.2 p.2)
      pair BatchBinary.encRow := link_poly.comp' ends
  have output : ComputableInPolyTime (fun p : List Nat × Nat =>
      (p.1.filter fun w => decide (p.2 < w)).map (link p.2)) context encCNF :=
    mapWithInput (f := fun (p : List Nat × Nat) w => link p.2 w) chosen row
  exact flatMapWithInput (f := fun (ns : List Nat) u => (ns.filter fun v => decide (u < v)).map (link u))
    id' output

private theorem core_poly : ComputableInPolyTime core encCNF encCNF := by
  have mask : ComputableInPolyTime (fun p : Bool × Nat => flip p.2)
      (encPair encBool encNat) encBool := flip_poly.comp (snd encBool encNat)
  have paint := (PolarityChange.formula_poly (mask := fun (_ : Bool) v => flip v) mask).comp
    ((const (encOut := encBool) false).prod attach_poly)
  exact (CNF.computableInPolyTime_relabel shift_poly).comp paint

theorem complete_poly : ComputableInPolyTime complete encCNF encCNF := by
  have active := (CNF.computableInPolyTime_distinctVars encNat).comp attach_poly
  exact (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (listAppend' core_poly (links_poly.comp active))

private theorem native_roots (f : CNF Nat) : HasTwoRoots (SupportBlindReduction.native f) := by
  let c : Clause Nat := [(1,false),(2,false),(7,false)]
  have sample : c ∈ DistinctSupportPins.pins.relabel Fin.val := by decide
  have member : c ∈ SupportBlindReduction.native f := List.mem_append_right _ sample
  exact ⟨1,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,member,false,by simp [c]⟩),
    2,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,member,false,by simp [c]⟩),by decide⟩

theorem normalized_roots (f : CNF Nat) : HasTwoRoots (SupportBlindReduction.reduceThreeSAT f) := by
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> exact native_roots _

abbrev DenseInput := {f : CNF Nat // DistinctThree f ∧ f.Nodup ∧
  (∀ u ∈ f.vars, ∀ v ∈ f.vars, u ≠ v → ∃ r ∈ f, (∃ l ∈ r, l.1 = u) ∧ (∃ l ∈ r, l.1 = v)) ∧
  BinaryInterfaceSaturation.fixed f ∧ (∀ b, UniformAutarky.step f b = f)}

def encDense : DenseInput ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def reduce (f : CNF Nat) : DenseInput :=
  let g := SupportBlindReduction.reduceThreeSAT f
  let shape := SupportBlindReduction.reduceThreeSAT_shape f
  let roots := normalized_roots f
  ⟨complete g, complete_distinct shape, complete_nodup g, complete_pairs roots,
    complete_fixed shape roots, uniform_fixed roots⟩

theorem reduce_poly : ComputableInPolyTime reduce encCNF encDense :=
  (complete_poly.comp SupportBlindReduction.reduceThreeSAT_poly).of_enc_eq (fun _ => rfl)

theorem reduce_correct (f : CNF Nat) : (reduce f).1.Satisfiable ↔ f ∈ ThreeSAT := by
  change (complete (SupportBlindReduction.reduceThreeSAT f)).Satisfiable ↔ f ∈ ThreeSAT
  rw [complete_sat,SupportBlindReduction.reduceThreeSAT_correct]
  exact (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)).symm

theorem P_eq_NP_of_dense_solver (ask : DenseInput → Bool)
    (native : ComputableInPolyTime ask encDense encBool)
    (correct : ∀ f, ask f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduce)
    (native.comp reduce_poly) (fun f => (correct _).trans (reduce_correct f)) enc

end CanonicalResidual.DenseCore

#print axioms CanonicalResidual.DenseCore.complete_poly
#print axioms CanonicalResidual.DenseCore.reduce_poly
#print axioms CanonicalResidual.DenseCore.reduce_correct
#print axioms CanonicalResidual.DenseCore.P_eq_NP_of_dense_solver
