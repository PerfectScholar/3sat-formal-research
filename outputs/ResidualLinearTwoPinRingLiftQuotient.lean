import ResidualLinearTwoPinRingLiftGeometry

namespace CanonicalResidual.LinearTwoPinMinimum.RingLift

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 480000

@[irreducible] def classRep (f : CNF Nat) (v : Nat) : Nat :=
  HornPair.representative (cofactor f) (BinaryQuotient.edges (cofactor f)) (name v 0)

private theorem on_track {n v i : Nat} (used : i < n) : name v i ∈ (track n v).vars :=
  CNF.mem_vars.mpr ⟨edge n v i,List.mem_map_of_mem (List.mem_range.mpr used),false,List.mem_cons_self⟩

private theorem on_core {f : CNF Nat} {v i : Nat} (active : v ∈ f.vars) (used : i < period f) :
    name v i ∈ (binaryPart f).vars := by
  obtain ⟨r,here,bit,lit⟩ := CNF.mem_vars.mp (on_track (v := v) used)
  exact CNF.mem_vars.mpr ⟨r,track_subset active here,bit,lit⟩

private theorem on_cofactor {f : CNF Nat} {v i : Nat} (active : v ∈ f.vars) (used : i < period f) :
    name v i ∈ (cofactor f).vars := by
  obtain ⟨r,here,bit,lit⟩ := CNF.mem_vars.mp (on_core active used)
  exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ here,bit,lit⟩

theorem cofactor_shared_of_rows {f : CNF Nat} (shape : TripleRows f) {v i : Nat}
    (active : v ∈ f.vars) (used : i < period f) :
    HornPair.representative (cofactor f) (BinaryQuotient.edges (cofactor f)) (name v i) = classRep f v := by
  rw [classRep]
  apply BinaryQuotient.shared_representative (b := false)
  · rw [smallRows_exact_of_rows shape]
    exact on_core active used
  · rw [smallRows_exact_of_rows shape]
    exact on_core active (by unfold period; omega)
  · intro a model
    rw [smallRows_exact_of_rows shape] at model
    have keeps : (track (period f) v).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (track_subset active hr)
    exact track_uniform keeps used

theorem cofactor_class_owner_of_rows {f : CNF Nat} (shape : TripleRows f) {v i : Nat}
    (active : v ∈ f.vars) (used : i < period f) :
    let s := HornPair.assignmentAt (cofactor f) (BinaryQuotient.edges (cofactor f)) (name v i)
    owner s.1 = v ∧ s.2 = false := by
  dsimp only
  let es := BinaryQuotient.edges (cofactor f)
  let s := HornPair.assignmentAt (cofactor f) es (name v i)
  have agrees (a : Nat → Bool) : signedValue (a (owner s.1)) s.2 = a v := by
    have allCore : (SignedSaturation.smallRows (cofactor f)).eval (a ∘ owner) = true := by
      rw [smallRows_exact_of_rows shape]
      exact binary_models f a
    have same := HornPair.assignmentAt_forced (es := es) (on_cofactor active used)
      (fun _ hit => BinaryQuotient.edge_core_sound (a ∘ owner) allCore hit)
    simpa only [SignedPropagationSubstitution.restore,Function.comp_apply,owner_name,s] using same
  have sign : s.2 = false := by simpa [signedValue] using agrees (fun _ => false)
  have own : owner s.1 = v := by
    simpa [signedValue,sign] using agrees (fun x => decide (x = v))
  exact ⟨own,sign⟩

theorem class_owner_of_rows {f : CNF Nat} (shape : TripleRows f) {v : Nat} (live : v ∈ f.vars) :
    owner (classRep f v) = v := by
  unfold classRep
  exact (cofactor_class_owner_of_rows shape live (i := 0) (by unfold period; omega)).1

theorem class_injective_of_rows {f : CNF Nat} (shape : TripleRows f) {u v : Nat}
    (hu : u ∈ f.vars) (hv : v ∈ f.vars) (same : classRep f u = classRep f v) : u = v := by
  simpa only [class_owner_of_rows shape hu,class_owner_of_rows shape hv] using congrArg owner same

private theorem rename_at {f : CNF Nat} (shape : TripleRows f) {v i : Nat}
    (active : v ∈ f.vars) (used : i < period f) (b : Bool) :
    SignedPropagationSubstitution.rename (HornPair.assignmentAt (cofactor f) (BinaryQuotient.edges (cofactor f)))
      (name v i,b) = (classRep f v,b) := by
  have first := cofactor_shared_of_rows shape active used
  have second := (cofactor_class_owner_of_rows shape active used).2
  simp only [SignedPropagationSubstitution.rename,first,second,signedValue,Bool.false_eq_true,ite_false]

private theorem binary_renames {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat} (used : r ∈ binaryPart f) :
    ∃ v, r.map (SignedPropagationSubstitution.rename (HornPair.assignmentAt (cofactor f) (BinaryQuotient.edges (cofactor f)))) =
      [(classRep f v,false),(classRep f v,true)] := by
  obtain ⟨v,live,inside⟩ := List.mem_flatMap.mp used
  obtain ⟨i,listed,rfl⟩ := List.mem_map.mp inside
  have active := CNF.mem_distinctVars.mp live
  have index := List.mem_range.mp listed
  exact ⟨v,by simp [edge,rename_at shape active index,rename_at shape active (successor_lt index)]⟩

private theorem payload_renames {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat} {i : Nat}
    (used : f[i]? = some r) :
    (payloadRow r i).map (SignedPropagationSubstitution.rename (HornPair.assignmentAt (cofactor f) (BinaryQuotient.edges (cofactor f)))) =
      r.relabel (classRep f) := by
  have index := (List.getElem?_eq_some_iff.mp used).1
  have rowMember := List.mem_iff_getElem?.mpr ⟨i,used⟩
  simp only [payloadRow,Clause.relabel,List.map_map]
  apply List.map_congr_left
  rintro ⟨v,b⟩ present
  exact rename_at shape (CNF.mem_vars.mpr ⟨r,rowMember,b,present⟩) (by unfold period; omega) b

private theorem quotient_row_names {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat} (used : r ∈ f) :
    ((r.relabel (classRep f)).map Prod.fst).Nodup := by
  obtain ⟨width,distinct⟩ := shape r used
  have original : (r.map Prod.fst).Nodup := by
    apply Twin.BinaryConsequences.nodup_of_full_card
    rw [List.length_map]
    exact distinct.trans width.symm
  have ordered : ((r.map Prod.fst).map (classRep f)).Nodup := by
    apply List.Nodup.map_on _ original
    intro u hu v hv same
    obtain ⟨lu,hitU,eqU⟩ := List.mem_map.mp hu
    obtain ⟨lv,hitV,eqV⟩ := List.mem_map.mp hv
    have inU : lu.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,used,lu.2,hitU⟩
    have inV : lv.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,used,lv.2,hitV⟩
    exact class_injective_of_rows shape (eqU ▸ inU) (eqV ▸ inV) same
  simpa only [Clause.relabel,List.map_map,Prod.map_fst'] using ordered

private theorem quotient_row_plain {f : CNF Nat} (shape : TripleRows f) {r : Clause Nat} (used : r ∈ f) :
    SignedPropagationSubstitution.tautology (r.relabel (classRep f)) = false ∧ (r.relabel (classRep f)).Nodup := by
  have names := quotient_row_names shape used
  refine ⟨Bool.eq_false_iff.mpr ?_,names.of_map Prod.fst⟩
  intro found
  obtain ⟨l,hit,opposite⟩ := List.any_eq_true.mp found
  have equal := List.inj_on_of_nodup_map names hit (List.contains_iff_mem.mp opposite)
    (show l.1 = (PropagationRepair.opposite l).1 from rfl)
  have bad := congrArg Prod.snd equal
  change l.2 = !l.2 at bad
  cases bit : l.2 <;> simp [bit] at bad

private theorem map_zipRows {A B : Type} (g : A → B) (xs : List A) (start : Nat) :
    (xs.zipIdx start).map (g ∘ Prod.fst) = xs.map g := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem quotient_exact_of_rows {f : CNF Nat} (shape : TripleRows f) :
    BinaryQuotient.prepare (cofactor f) = (f.relabel (classRep f)).dedup := by
  let s := HornPair.assignmentAt (cofactor f) (BinaryQuotient.edges (cofactor f))
  let mapRow := List.map (SignedPropagationSubstitution.rename s)
  let nonTaut (r : Clause Nat) := !SignedPropagationSubstitution.tautology r
  have erase : ((binaryPart f).map mapRow).filter nonTaut = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨raw,hit,rfl⟩ := List.mem_map.mp used
    obtain ⟨v,eq⟩ := binary_renames shape hit
    change ¬ nonTaut (raw.map (SignedPropagationSubstitution.rename _)) = true
    rw [eq]
    simp [nonTaut,SignedPropagationSubstitution.tautology,PropagationRepair.opposite]
  have renameRows : (payload f).map mapRow = f.relabel (classRep f) := by
    unfold payload CNF.relabel
    rw [List.map_map,← map_zipRows (Clause.relabel (classRep f)) f 0]
    apply List.map_congr_left
    intro row used
    exact payload_renames shape (List.mem_zipIdx_iff_getElem?.mp used)
  have retain : ((f.relabel (classRep f))).filter nonTaut = f.relabel (classRep f) := by
    apply List.filter_eq_self.mpr
    intro r used
    obtain ⟨raw,hit,rfl⟩ := List.mem_map.mp used
    simp [nonTaut,(quotient_row_plain shape hit).1]
  have clean : HornPair.clean (f.relabel (classRep f)) = f.relabel (classRep f) := by
    unfold HornPair.clean
    conv_rhs => rw [← List.map_id (f.relabel (classRep f))]
    apply List.map_congr_left
    intro r used
    obtain ⟨raw,hit,rfl⟩ := List.mem_map.mp used
    exact List.dedup_eq_self.mpr (quotient_row_plain shape hit).2
  change (HornPair.clean (((cofactor f).map mapRow).filter nonTaut)).dedup = _
  rw [cofactor,List.map_append,List.filter_append,erase,renameRows,retain,List.nil_append,clean]

theorem quotient_eval_of_rows {f : CNF Nat} (shape : TripleRows f) (a : Nat → Bool) :
    (BinaryQuotient.prepare (cofactor f)).eval a = f.eval (a ∘ classRep f) := by
  have dup (g : CNF Nat) : CNF.eval a g.dedup = g.eval a := by
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_eq_true_iff,List.mem_dedup]
  rw [quotient_exact_of_rows shape,dup,CNF.eval_relabel]


theorem cofactor_shared {f : CNF Nat} (shape : DistinctThree f) {v i : Nat}
    (active : v ∈ f.vars) (used : i < period f) :
    HornPair.representative (cofactor f) (BinaryQuotient.edges (cofactor f)) (name v i) = classRep f v :=
  cofactor_shared_of_rows shape.1 active used

theorem cofactor_class_owner {f : CNF Nat} (shape : DistinctThree f) {v i : Nat}
    (active : v ∈ f.vars) (used : i < period f) :
    let s := HornPair.assignmentAt (cofactor f) (BinaryQuotient.edges (cofactor f)) (name v i)
    owner s.1 = v ∧ s.2 = false :=
  cofactor_class_owner_of_rows shape.1 active used

theorem class_owner {f : CNF Nat} (shape : DistinctThree f) {v : Nat} (live : v ∈ f.vars) :
    owner (classRep f v) = v :=
  class_owner_of_rows shape.1 live

theorem class_injective {f : CNF Nat} (shape : DistinctThree f) {u v : Nat}
    (hu : u ∈ f.vars) (hv : v ∈ f.vars) (same : classRep f u = classRep f v) : u = v :=
  class_injective_of_rows shape.1 hu hv same

theorem quotient_exact {f : CNF Nat} (shape : DistinctThree f) :
    BinaryQuotient.prepare (cofactor f) = (f.relabel (classRep f)).dedup :=
  quotient_exact_of_rows shape.1

theorem quotient_eval {f : CNF Nat} (shape : DistinctThree f) (a : Nat → Bool) :
    (BinaryQuotient.prepare (cofactor f)).eval a = f.eval (a ∘ classRep f) :=
  quotient_eval_of_rows shape.1 a

end CanonicalResidual.LinearTwoPinMinimum.RingLift
