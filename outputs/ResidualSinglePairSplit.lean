import ResidualSinglePairPivotNative
import ResidualTwoTerminalControlSyntax
import Mathlib.Data.List.Sigma

/-! The width-free schedule removes all remaining private splits from the actual residual. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM SinglePairPivot

private theorem rowCount_restrict (f : CNF Nat) (v : Nat) (b : Bool) (l : Literal Nat) :
    rowCount (f.restrict v b) l ≤ rowCount f l := by
  unfold rowCount CNF.restrict
  rw [List.countP_map]
  apply le_trans (List.countP_mono_left (q := (·.contains l)) ?_)
  · exact (List.filter_sublist (p := fun r : Clause Nat => decide ((v,b) ∉ r)) (l := f)).countP_le
  · intro r _ h
    exact List.contains_iff_mem.mpr (List.mem_filter.mp (List.contains_iff_mem.mp h)).1

private theorem rowCount_restrictList (f : CNF Nat) (ps : List (Literal Nat)) (l : Literal Nat) :
    rowCount (f.restrictList ps) l ≤ rowCount f l := by
  induction ps generalizing f with
  | nil => exact le_rfl
  | cons p ps ih => exact (ih (f.restrict p.1 p.2)).trans (rowCount_restrict f p.1 p.2 l)

private theorem rowCount_relabel {name : Nat → Nat} (inj : Function.Injective name)
    (f : CNF Nat) (v : Nat) (b : Bool) :
    rowCount (f.relabel name) (name v,b) = rowCount f (v,b) := by
  have sameRow (r : Clause Nat) : (r.relabel name).contains (name v,b) = r.contains (v,b) := by
    rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
    change (name v,b) ∈ r.map (fun l => (name l.1,l.2)) ↔ (v,b) ∈ r
    constructor
    · rintro h
      obtain ⟨⟨w,s⟩,hr,eq⟩ := List.mem_map.mp h
      obtain ⟨same,sign⟩ := Prod.mk.inj eq
      exact (inj same) ▸ sign ▸ hr
    · exact fun h => List.mem_map_of_mem (f := fun l : Literal Nat => (name l.1,l.2)) h
  simp only [rowCount,CNF.relabel,List.countP_map,Function.comp_def,sameRow]

private theorem block_occurrences (r : Clause Nat) (j i : Nat) (b : Bool) :
    rowCount (activatedBlock (r,j)) (splitName i,b) ≤ if j = i then 1 else 0 := by
  have off (l : Literal Nat) : (splitName i,b) ≠ (inputName l.1,l.2) :=
    fun eq => inputName_ne_split l.1 i (congrArg Prod.fst eq).symm
  have short (s : Clause Nat) : rowCount [s.relabel inputName] (splitName i,b) = 0 := by
    have absent : (splitName i,b) ∉ s.relabel inputName := by
      intro h
      obtain ⟨l,_,same⟩ := List.mem_map.mp h
      exact off l same.symm
    simp [rowCount,absent]
  have small (s : Clause Nat) :
      rowCount [s.relabel inputName] (splitName i,b) ≤ if j = i then 1 else 0 :=
    (short s).le.trans (Nat.zero_le _)
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,_ | ⟨w,rest⟩⟩⟩⟩
  · exact small _
  · exact small _
  · exact small _
  · change rowCount [[(inputName l.1,l.2),(splitName j,true)],
        [(splitName j,false),(inputName m.1,m.2),(inputName n.1,n.2)]] (splitName i,b) ≤ _
    cases b <;> by_cases same : j = i <;>
      simp_all [rowCount,splitName_injective.eq_iff,Ne.symm]
  · exact small _

theorem body_split_occurrences (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) (i : Nat) (b : Bool) :
    rowCount (activatedBody f) (splitName i,b) ≤ 1 := by
  let l := (splitName i,b)
  have tally (xs : List (Clause Nat × Nat)) : rowCount (xs.flatMap activatedBlock) l ≤ (xs.map Prod.snd).count i := by
    induction xs with
    | nil => exact le_rfl
    | cons q qs ih =>
      have bound := block_occurrences q.1 q.2 i b
      change rowCount (activatedBlock q) l ≤ _ at bound
      simp only [List.flatMap_cons,List.map_cons,List.count_cons,rowCount,List.countP_append]
      change rowCount (activatedBlock q) l + rowCount (qs.flatMap activatedBlock) l ≤ _
      by_cases same : q.2 = i <;> simp [same] at bound ⊢ <;> omega
  rw [activatedBody_blocks f wide]
  exact (tally _).trans (List.nodup_iff_count.mp (List.nodup_zipIdx_map_snd f) i)

theorem reveal_split_occurrences (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3)
    (noEmpty : [] ∉ reveal f) (i : Nat) (b : Bool) :
    rowCount (reveal f) (sourceName (splitName i),b) ≤ 1 := by
  obtain ⟨ps,sub⟩ := reveal_sublist_activated f noEmpty
  apply le_trans (sub.countP_le (p := (·.contains (sourceName (splitName i),b))))
  apply le_trans (rowCount_restrictList _ ps _)
  have injective : Function.Injective sourceName := fun _ _ same => by unfold sourceName at same; omega
  rw [rowCount_relabel injective]
  exact body_split_occurrences f wide i b

theorem prepare_reveal_removes_splits (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3)
    (noEmpty : [] ∉ reveal f) (i : Nat) : sourceName (splitName i) ∉ (prepare (reveal f)).vars :=
  prepare_removes (reveal f) _ (reveal_split_occurrences f wide noEmpty i)

theorem prepare_reveal_sat (f : CNF Nat) : (prepare (reveal f)).Satisfiable ↔ f.Satisfiable :=
  (prepare_sat (reveal f)).trans (reveal_sat f)

theorem prepare_reveal_poly : ComputableInPolyTime (prepare ∘ reveal) encCNF encCNF :=
  prepare_poly.comp reveal_poly

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reveal_split_occurrences
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.prepare_reveal_removes_splits
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.prepare_reveal_sat
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.prepare_reveal_poly
