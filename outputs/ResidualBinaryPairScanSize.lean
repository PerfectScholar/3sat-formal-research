import ResidualBinaryPairScan

/-! The pair replacement retains the old binary rows and never increases encoded row size. -/
namespace CanonicalResidual.BinaryPairScan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

private abbrev encRow := BatchBinary.encRow

def bits (s : State) : Nat := (encCNF s.1).length + (encCNF s.2).length

private theorem bits_cons (r : Clause Nat) (f : CNF Nat) :
    (encCNF (r::f)).length = 2*(encRow r).length+1+(encCNF f).length := by
  change (encList encRow (r::f)).length = _ + (encList encRow f).length
  simp only [length_encList,List.map_cons,List.sum_cons]

private theorem bits_append (f g : CNF Nat) :
    (encCNF (f++g)).length = (encCNF f).length + (encCNF g).length := by
  change (encList encRow (f++g)).length = (encList encRow f).length + (encList encRow g).length
  rw [encList_append,List.length_append]

private theorem bits_perm {f g : CNF Nat} (p : f.Perm g) : (encCNF f).length = (encCNF g).length := by
  change (encList encRow f).length = (encList encRow g).length
  rw [length_encList encRow f,length_encList encRow g]
  exact (p.map (fun a => 2*(encRow a).length+1)).sum_eq

private theorem select_size (b : CNF Nat) (pool : BatchBinary.Pool) (r : Clause Nat) :
    (encRow ((BatchBinary.select b pool r).getD [])).length ≤ (encRow r).length := by
  rcases r with _ | ⟨a,_ | ⟨c,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩
  all_goals simp only [BatchBinary.select,Option.getD_none,length_encList,List.map_nil,List.sum_nil]
  all_goals try omega
  cases ab : BatchBinary.pairPossible b pool a c <;>
    cases ac : BatchBinary.pairPossible b pool a d <;>
    cases bc : BatchBinary.pairPossible b pool c d <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,Option.getD_none,Option.getD_some,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega

private theorem selected_rows_size (b : CNF Nat) (pool : BatchBinary.Pool) (rows : CNF Nat) :
    (encCNF (rows.map fun r => (BatchBinary.select b pool r).getD [])).length ≤ (encCNF rows).length := by
  induction rows with
  | nil => exact le_rfl
  | cons r rest ih =>
    have row := select_size b pool r
    simp only [List.map_cons,bits_cons]
    omega

private theorem run_output {q : BatchBinary.Batch} {g : CNF Nat} (h : BatchBinary.run q = some g) :
    ∃ pool, g = q.1 ++ q.2.map (fun r => (BatchBinary.select q.1 pool r).getD []) := by
  cases shape : BatchBinary.shape q with
  | false => simp [BatchBinary.run,shape] at h
  | true =>
    cases chosen : BatchBinary.enumerate (BatchBinary.capacity q) q.2 with
    | none => simp [BatchBinary.run,shape,BatchBinary.summarize,chosen] at h
    | some pool =>
      have good : BatchBinary.collect q pool = some g := by
        simpa [BatchBinary.run,shape,BatchBinary.summarize,chosen] using h
      let opts := q.2.map (BatchBinary.select q.1 pool)
      change (if opts.all Option.isSome then some (q.1 ++ opts.map (·.getD [])) else none) = some g at good
      cases ready : opts.all Option.isSome with
      | false => simp [ready] at good
      | true =>
        have exact_ : q.1 ++ opts.map (·.getD []) = g := by simpa [ready] using good
        exact ⟨pool,by simpa only [opts,List.map_map,Function.comp_def] using exact_.symm⟩

theorem run_keeps_base {q : BatchBinary.Batch} {g : CNF Nat} (h : BatchBinary.run q = some g) :
    q.1 ⊆ g := by
  obtain ⟨pool,rfl⟩ := run_output h
  exact fun _ used => List.mem_append_left _ used

theorem run_length {q : BatchBinary.Batch} {g : CNF Nat} (h : BatchBinary.run q = some g) :
    g.length = q.1.length + q.2.length := by
  obtain ⟨_,rfl⟩ := run_output h
  simp

theorem run_bits {q : BatchBinary.Batch} {g : CNF Nat} (h : BatchBinary.run q = some g) :
    (encCNF g).length ≤ bits q := by
  obtain ⟨pool,rfl⟩ := run_output h
  rw [bits_append]
  exact Nat.add_le_add_left (selected_rows_size q.1 pool q.2) _

theorem advance_bits {s out : State} (accepted : advance s = some out) : bits out ≤ bits s := by
  obtain ⟨p,seen,certificate,remainder⟩ := advance_witness accepted
  have small := run_bits certificate
  have together := bits_perm (partition_perm seen)
  rw [bits_append,remainder] at together
  unfold bits at small ⊢
  dsimp only at small
  omega

theorem step_bits (t : Flagged) : bits (step t).2 ≤ bits t.2 := by
  rcases t with ⟨frozen,s⟩
  cases frozen
  · cases found : advance s with
    | none => simp [step,found]
    | some out => simpa [step,found] using advance_bits found
  · exact le_rfl

theorem saturate_bits (s : State) : bits (saturate s) ≤ bits s := by
  have bound (n : Nat) : bits ((step^[n] (false,s)).2) ≤ bits s := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_bits _).trans ih
  exact bound _

end CanonicalResidual.BinaryPairScan

#print axioms CanonicalResidual.BinaryPairScan.advance_bits
#print axioms CanonicalResidual.BinaryPairScan.saturate_bits
