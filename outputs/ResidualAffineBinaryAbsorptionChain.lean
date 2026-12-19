import ResidualAffineBinaryAbsorption

/-! A whole binary frame can discharge a clause whose proof needs arbitrarily many frame rows. -/
namespace CanonicalResidual.AffineBinaryAbsorption.Chain

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (deny opposite)
open AffineClauseLearning (pin)

private def edge (i j : Nat) : Clause Nat := [(i,false),(j,true)]

def path (n : Nat) : CNF Nat := (List.range n).map fun i => edge i (i+1)

def base (n : Nat) : State := ([⟨[n+1,0,n],false⟩],edge n 0 :: path n)

def target (n : Nat) : Clause Nat := [(n+1,false),(n+2,true),(n+3,true)]

private theorem edge_exact (a : Nat → Bool) (i j : Nat) :
    (edge i j).eval a = true ↔ a i = true → a j = true := by
  cases hi : a i <;> cases hj : a j <;> simp [edge,Clause.eval_cons,Literal.eval,hi,hj]

private theorem frame_width (n : Nat) : ∀ r ∈ (base n).2, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | rest
  · rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp rest
    rfl

private theorem frame_names {n v : Nat} (used : v ∈ (base n).2.vars) : v ≤ n := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_cons.mp hr with rfl | rest
  · simp [edge] at hl
    omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp rest
    have inside := List.mem_range.mp hi
    simp [edge] at hl
    omega

theorem whole_frame_entails (n : Nat) (a : Nat → Bool)
    (affine : (base n).1.Holds a) (edges : (base n).2.eval a = true) : (target n).eval a = true := by
  have step (i : Nat) (hi : i < n) (yes : a i = true) : a (i+1) = true := by
    have hit : edge i (i+1) ∈ (base n).2 :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hi))
    exact (edge_exact a i (i+1)).mp ((CNF.eval_eq_true_iff ..).mp edges _ hit) yes
  have forward (start : a 0 = true) (i : Nat) : i ≤ n → a i = true := by
    induction i with
    | zero => exact fun _ => start
    | succ i ih => exact fun hi => step i (by omega) (ih (by omega))
  have reverse : a n = true → a 0 = true :=
    (edge_exact a n 0).mp ((CNF.eval_eq_true_iff ..).mp edges _ List.mem_cons_self)
  have parity := affine ⟨[n+1,0,n],false⟩ List.mem_cons_self
  have zero : a (n+1) = false := by
    cases h₀ : a 0 <;> cases hₙ : a n <;> cases h : a (n+1) <;>
      simp [AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false,h₀,hₙ,h] at parity ⊢
    · exact Bool.noConfusion (h₀.symm.trans (reverse hₙ))
    · simpa [hₙ] using forward h₀ n le_rfl
  simp [target,Clause.eval_cons,Literal.eval,zero]

private theorem counter_narrow (n : Nat) :
    AffineWidthTwo.Narrow (AffineAbsorption.project (counter (base n) (target n),[])).1 := by
  let s := counter (base n) (target n)
  intro e he
  change e ∈ AffineRows.project s.1 (AffineAbsorption.hidden (s,[])) at he
  have sub := AffineRows.project_board s.1 _ e he
  have names : e.vars ⊆ [0,n] := by
    intro v hv
    have live := sub.subset hv
    have inside : v ≤ n := by
      by_contra beyond
      have blocked : v ∉ s.2.vars := fun yes => beyond (frame_names yes)
      have hide : v ∈ AffineAbsorption.hidden (s,[]) := by
        simp [AffineAbsorption.hidden,live,blocked]
      exact (AffineRows.project_omits _ _ hide e he) hv
    obtain ⟨p,hp,here⟩ := XORSAT.mem_labels.mp live
    simp [s,counter,base,target,deny,pin,opposite] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp at here ⊢ <;> omega
  simpa using (sub.nodup (XORSAT.nodup_labels s.1)).length_le_of_subset names

theorem whole_frame_detected (n : Nat) : proves (base n) (target n) = true := by
  let s := counter (base n) (target n)
  let e := (AffineAbsorption.project (s,[])).1
  have fitted : s.2.all binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (frame_width n r hr)
  have replaceable : (AffineWidthTwo.replace e).isSome = true :=
    (AffineWidthTwo.replace_complete e).mpr ⟨e,counter_narrow n,fun _ => Iff.rfl⟩
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp replaceable
  have solves : solveBinary s = some (TwoSAT.solve (s.2 ++ AffineWidthTwo.asCNF g)) := by
    change (if s.2.all binary then (AffineWidthTwo.replace e).map _ else none) = _
    simp [fitted,hit]
  exact (proves_exact_when_decided solves).mpr (whole_frame_entails n)

theorem missing_forward_has_countermodel {n j : Nat} (hj : j < n) {f : CNF Nat}
    (sub : f ⊆ (base n).2) (missing : edge j (j+1) ∉ f) :
    ∃ a, (base n).1.Holds a ∧ f.eval a = true ∧ (target n).eval a = false := by
  let a (i : Nat) := decide (i ≤ j ∨ i = n+1)
  have first : a 0 = true := by simp [a]
  have last : a n = false := by simp [a,show ¬ n ≤ j by omega]
  have term : a (n+1) = true := by simp [a]
  have extra1 : a (n+2) = false := by simp [a,show ¬ n+2 ≤ j by omega]
  have extra2 : a (n+3) = false := by simp [a,show ¬ n+3 ≤ j by omega]
  refine ⟨a,?_,?_,by simp [target,Clause.eval_cons,Literal.eval,term,extra1,extra2]⟩
  · simp [base,AffineSystem.Holds,AffineEquation.Holds,first,last,term,Bool.add_eq_xor,Bool.zero_eq_false]
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases List.mem_cons.mp (sub hr) with rfl | forward
    · exact (edge_exact a n 0).mpr (fun _ => first)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp forward
      have within := List.mem_range.mp hi
      have distinct : i ≠ j := fun same => missing (same ▸ hr)
      apply (edge_exact a i (i+1)).mpr
      simp [a,show i ≠ n+1 by omega]
      omega

theorem few_rows_have_countermodel {n : Nat} {f : CNF Nat} (sub : f ⊆ (base n).2)
    (small : f.length < n) : ∃ a, (base n).1.Holds a ∧ f.eval a = true ∧ (target n).eval a = false := by
  have missing : ∃ j < n, edge j (j+1) ∉ f := by
    by_contra no
    have covered : path n ⊆ f := by
      intro r hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      by_contra absent
      exact no ⟨j,List.mem_range.mp hj,absent⟩
    have injective : Function.Injective (fun (j : Nat) => edge j (j+1)) := by
      intro x y equal
      simpa [edge] using congrArg (fun (r : Clause Nat) => (r.headD (0,false)).1) equal
    have nodup : (path n).Nodup := (List.nodup_range (n := n)).map injective
    have enough := nodup.length_le_of_subset covered
    simp [path] at enough
    omega
  obtain ⟨j,hj,hjmissing⟩ := missing
  exact missing_forward_has_countermodel hj sub hjmissing

end CanonicalResidual.AffineBinaryAbsorption.Chain
