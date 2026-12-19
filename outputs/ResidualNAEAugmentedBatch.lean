import ResidualNAEAugmented
import ResidualBinaryPairScanSize

/-! Tautologies can move into the binary core while every original row stays pending. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL
open ConsequenceClosure (ValidRow)

private theorem raw_pair_not_closed {edges : Hypergraph} (size : ThreeUniform edges)
    {r s : Clause Nat} (rr : r ∈ encode edges) (ss : s ∈ encode edges) :
    ¬ BoundaryStates.MajorityClosed (fun a => CNF.eval a [r,s] = true) := by
  intro closed
  have shape : BatchBinary.shape ([],[r,s]) = true := (BatchBinary.shape_iff _).mpr
    ⟨by simp [LocalBinary.Binary],by simp [(shape_encode size r rr).1,(shape_encode size s ss).1]⟩
  obtain ⟨g,accepted⟩ := BatchBinary.run_complete shape (by change 9 ≤ 9; decide)
    ((SemanticBinary.exact_binary_iff [r,s]).mpr closed)
  rw [row_pair_declines size rr ss] at accepted
  contradiction

private theorem no_original_first {edges : Hypergraph} (size : ThreeUniform edges)
    {r s : Clause Nat} (original : OriginalRow edges r)
    (other : ValidRow s ∨ OriginalRow edges s) :
    ¬ BoundaryStates.MajorityClosed (fun a => CNF.eval a [r,s] = true) := by
  obtain ⟨e,he,b,equal⟩ := original
  let first := row e b
  have known : first ∈ encode edges := mem_encode.mpr ⟨e,he,b,rfl⟩
  rcases other with valid | ⟨q,hq,c,otherEq⟩
  · have point (a : Nat → Bool) : CNF.eval a [r,s] = CNF.eval a [first,first] := by
      simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,
        eval_eq_of_toFinset_eq equal,valid a,Bool.and_self]
      rfl
    intro closed
    apply raw_pair_not_closed size known known
    simpa only [point] using closed
  · let second := row q c
    have also : second ∈ encode edges := mem_encode.mpr ⟨q,hq,c,rfl⟩
    have point (a : Nat → Bool) : CNF.eval a [r,s] = CNF.eval a [first,second] := by
      simp only [CNF.eval_cons,eval_eq_of_toFinset_eq equal,eval_eq_of_toFinset_eq otherEq]
      rfl
    intro closed
    apply raw_pair_not_closed size known also
    simpa only [point] using closed

private theorem accepted_pair_valid {edges : Hypergraph} (size : ThreeUniform edges)
    {base g : CNF Nat} {r s : Clause Nat} (context : ∀ q ∈ base, ValidRow q)
    (first : ValidRow r ∨ OriginalRow edges r) (second : ValidRow s ∨ OriginalRow edges s)
    (found : BatchBinary.run (base,[r,s]) = some g) :
    ValidRow r ∧ ValidRow s := by
  obtain ⟨width,correct⟩ := BatchBinary.run_sound found
  have point (a : Nat → Bool) : g.eval a = CNF.eval a [r,s] := by
    have yes := (CNF.eval_eq_true_iff ..).mpr (fun q hq => context q hq a)
    simpa [CNF.eval_append,yes] using correct a
  have closed := BinaryCoreSummary.widthTwo_majority g width
  have pairClosed : BoundaryStates.MajorityClosed (fun a => CNF.eval a [r,s] = true) := by
    simpa only [point] using closed
  have swapped : BoundaryStates.MajorityClosed (fun a => CNF.eval a [s,r] = true) := by
    have same (a : Nat → Bool) : CNF.eval a [r,s] = CNF.eval a [s,r] :=
      BinaryPairScan.eval_perm (List.Perm.swap s r []) a
    simpa only [← same] using pairClosed
  refine ⟨?_,?_⟩
  · exact first.resolve_right (fun original => no_original_first size original second pairClosed)
  · exact second.resolve_right (fun original => no_original_first size original first swapped)

private structure BatchInvariant (edges : Hypergraph) (source : CNF Nat) (s : LocalBinary.State) : Prop where
  width : LocalBinary.Binary s.1
  validCore : ∀ r ∈ s.1, ValidRow r
  pending : s.2 ⊆ source
  ternary : ∀ r ∈ s.2, r.length = 3
  retains : encode edges ⊆ s.2

private theorem start_batch {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (form : Augmented edges f) : BatchInvariant edges f (LocalBinary.saturate f) := by
  have base : ∀ a : Nat → Bool, True → (LocalBinary.start f).1.eval a = true := by
    intro a _
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨raw,short⟩ := List.mem_filter.mp hr
    rcases form.rows r raw with valid | original
    · exact valid a
    · have len : r.length ≤ 2 := of_decide_eq_true short
      have shape := (original_shape size (form.width r raw) original).1
      exact False.elim (by omega)
  have classify : ∀ r ∈ (LocalBinary.start f).2,
      (∀ a : Nat → Bool, True → r.eval a = true) ∨ LocalBinary.FreeTernary (fun _ => True) r := by
    intro r hr
    have source := (List.mem_filter.mp hr).1
    rcases form.rows r source with valid | original
    · exact .inl fun a _ => valid a
    · obtain ⟨width,support⟩ := original_shape size (form.width r source) original
      exact .inr ⟨width,support,fun a => ⟨a,trivial,fun _ _ => rfl⟩⟩
  obtain ⟨width,implied,sub,stays⟩ := LocalBinary.saturation_background base classify
  refine ⟨width,fun r hr a => (CNF.eval_eq_true_iff ..).mp (implied a trivial) r hr,?_,?_,?_⟩
  · exact fun _ hr => (List.mem_filter.mp (sub hr)).1
  · intro r hr
    obtain ⟨old,notBinary⟩ := List.mem_filter.mp (sub hr)
    have no : ¬ r.length ≤ 2 := by simpa [LocalBinary.isBinary] using notBinary
    have width := form.width r old
    omega
  · intro r hr
    obtain ⟨width,support⟩ := shape_encode size r hr
    apply stays r (List.mem_filter.mpr ⟨form.original hr,by simp [LocalBinary.isBinary,width]⟩)
    exact ⟨width,support,fun a => ⟨a,trivial,fun _ _ => rfl⟩⟩

private theorem advance_batch {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (form : Augmented edges f) {s out : LocalBinary.State} (invariant : BatchInvariant edges f s)
    (move : BinaryPairScan.advance s = some out) : BatchInvariant edges f out := by
  obtain ⟨p,seen,found,remainder⟩ := BinaryPairScan.advance_witness move
  let left := s.2.getD p.1 []
  let right := (BinaryPairScan.eraseAt s.2 p.1).getD p.2 []
  have memberLeft : left ∈ s.2 :=
    BinaryPairScan.selected_mem seen left (by change left ∈ [left,right]; simp)
  have memberRight : right ∈ s.2 :=
    BinaryPairScan.selected_mem seen right (by change right ∈ [left,right]; simp)
  have valid := accepted_pair_valid size invariant.validCore
    (form.rows left (invariant.pending memberLeft)) (form.rows right (invariant.pending memberRight)) found
  have ⟨width,_,pending,_⟩ := BinaryPairScan.advance_spec move
  refine ⟨width,?_,fun _ hr => invariant.pending (pending hr),fun r hr => invariant.ternary r (pending hr),?_⟩
  · intro r hr a
    apply (CNF.eval_eq_true_iff ..).mp _ r hr
    have yes := (CNF.eval_eq_true_iff ..).mpr (fun q hq => invariant.validCore q hq a)
    rw [(BatchBinary.run_sound found).2 a,CNF.eval_append,yes]
    change (true && CNF.eval a [left,right]) = true
    simp [CNF.eval_cons,valid.1 a,valid.2 a]
  · intro r hr
    have member := (BinaryPairScan.partition_perm seen).mem_iff.mpr (invariant.retains hr)
    rcases List.mem_append.mp member with selected | later
    · change r ∈ [left,right] at selected
      obtain ⟨e,_,b,eq⟩ := mem_encode.mp hr
      have which : r = left ∨ r = right := by simpa using selected
      have validRow : ValidRow r := by
        rcases which with rfl | rfl
        · exact valid.1
        · exact valid.2
      rw [eq] at validRow
      exact (original_not_valid b validRow).elim
    · exact remainder ▸ later

private theorem invariant_prepare {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (form : Augmented edges f) : BatchInvariant edges f (BinaryPairScan.prepare f) := by
  let s := LocalBinary.saturate f
  have inv (n : Nat) : BatchInvariant edges f ((BinaryPairScan.step^[n] (false,s)).2) := by
    induction n with
    | zero => exact start_batch size form
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases h : (BinaryPairScan.step^[n] (false,s)) with
      | mk done t =>
        rw [h] at ih
        cases done
        · cases move : BinaryPairScan.advance t with
          | none => simpa [BinaryPairScan.step,move] using ih
          | some out => simpa [BinaryPairScan.step,move] using advance_batch size form ih move
        · exact ih
  exact inv _

theorem augmented_prepare {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (form : Augmented edges f) :
    Augmented edges (LocalBinary.output (BinaryPairScan.prepare f)) ∧
      encode edges ⊆ (BinaryPairScan.prepare f).2 := by
  have inv := invariant_prepare size form
  refine ⟨⟨?_,fun _ hr => List.mem_append_right _ (inv.retains hr),?_⟩,inv.retains⟩
  · intro r hr
    rcases List.mem_append.mp hr with core | pending
    · exact (inv.width r core).trans (by decide)
    · exact (inv.ternary r pending).le
  · intro r hr
    rcases List.mem_append.mp hr with core | pending
    · exact .inl (inv.validCore r core)
    · exact form.rows r (inv.pending pending)

private theorem inserted_rows (s : LocalBinary.State) (r : Clause Nat) :
    (LocalBinary.insertRow s r).1.length + (LocalBinary.insertRow s r).2.length =
      s.1.length + s.2.length + 1 := by
  cases h : LocalBinary.tryRow s.1 r <;> simp [LocalBinary.insertRow,h] <;> omega

private theorem fold_rows (rows : CNF Nat) (s : LocalBinary.State) :
    let out := rows.foldl LocalBinary.insertRow s
    out.1.length + out.2.length = s.1.length + s.2.length + rows.length := by
  induction rows generalizing s with
  | nil => simp
  | cons r rows ih =>
    simp only [List.foldl_cons,List.length_cons,ih,inserted_rows]
    omega

private theorem sweep_rows (s : LocalBinary.State) :
    (LocalBinary.sweep s).1.length + (LocalBinary.sweep s).2.length = s.1.length + s.2.length := by
  simpa [LocalBinary.sweep] using fold_rows s.2 (s.1,[])

private theorem start_rows (f : CNF Nat) :
    (LocalBinary.start f).1.length + (LocalBinary.start f).2.length = f.length := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    change (f.filter LocalBinary.isBinary).length + (f.filter (fun r => !LocalBinary.isBinary r)).length =
      f.length at ih
    unfold LocalBinary.start
    cases h : LocalBinary.isBinary r <;> simp [h] <;> omega

private theorem local_rows (f : CNF Nat) :
    (LocalBinary.saturate f).1.length + (LocalBinary.saturate f).2.length = f.length := by
  have each (n : Nat) : let s := LocalBinary.sweep^[n] (LocalBinary.start f)
      s.1.length + s.2.length = f.length := by
    induction n with
    | zero => exact start_rows f
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (sweep_rows _).trans ih
  exact each _

private theorem advance_rows {s out : LocalBinary.State} (move : BinaryPairScan.advance s = some out) :
    out.1.length + out.2.length = s.1.length + s.2.length := by
  obtain ⟨p,seen,found,remainder⟩ := BinaryPairScan.advance_witness move
  have hlen := BinaryPairScan.run_length found
  have perm := (BinaryPairScan.partition_perm seen).length_eq
  simp only [List.length_append,remainder] at perm
  change out.1.length = s.1.length + (BinaryPairScan.partition s.2 p).1.length at hlen
  omega

theorem prepared_rows (f : CNF Nat) :
    (BinaryPairScan.prepare f).1.length + (BinaryPairScan.prepare f).2.length = f.length := by
  let s := LocalBinary.saturate f
  have count (n : Nat) : let out := (BinaryPairScan.step^[n] (false,s)).2
      out.1.length + out.2.length = f.length := by
    induction n with
    | zero => exact local_rows f
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      cases h : BinaryPairScan.step^[n] (false,s) with
      | mk done t =>
        rw [h] at ih
        cases done
        · cases move : BinaryPairScan.advance t with
          | none => simpa [BinaryPairScan.step,move] using ih
          | some out => simpa [BinaryPairScan.step,move] using (advance_rows move).trans ih
        · exact ih
  exact count _

theorem batch_declines_augmented {edges : Hypergraph} {f : CNF Nat} (size : ThreeUniform edges)
    (form : Augmented edges f) (over : (f.length+1)^2 < 3^(encode edges).length) :
    BatchBinary.run (BinaryPairScan.prepare f) = none := by
  have inv := invariant_prepare size form
  have included : (encode edges).toFinset ⊆ (BinaryPairScan.prepare f).2.toFinset :=
    fun _ hr => List.mem_toFinset.mpr (inv.retains (List.mem_toFinset.mp hr))
  have counted := Finset.card_le_card included
  rw [List.toFinset_card_of_nodup (encode_nodup edges size)] at counted
  have len := counted.trans (List.toFinset_card_le _)
  have beyond := over.trans_le (Nat.pow_le_pow_right (by decide : 0 < (3 : Nat)) len)
  apply BatchBinary.run_refuses_excess inv.ternary
  simpa only [BatchBinary.capacity,prepared_rows] using beyond

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.augmented_prepare
#print axioms CanonicalResidual.NAE.prepared_rows
#print axioms CanonicalResidual.NAE.batch_declines_augmented
