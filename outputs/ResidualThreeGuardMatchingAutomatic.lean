import ResidualThreeGuardMatchingNative
import ResidualScopeGuardComponentNative

/-! Find private matching regions from a raw formula and a trial boundary. -/
namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.GuardComponents (Block splitComponents components_cover)
open GuardedCoreProjection (Projects)
open Distributed (Network)

set_option maxHeartbeats 670000

def tagged (q : Query) : Block := q.1.map fun r => (r,interior q.2 r)
def privateRows (b : Block) : Block := b.filter (fun r => !r.2.isEmpty)
def baseRows (b : Block) : CNF Nat := (b.filter (fun r => r.2.isEmpty)).map Prod.fst
def grouped (b : Block) : List (CNF Nat) := (splitComponents (privateRows b)).map (List.map Prod.fst)
def layout (q : Query) : Network := (baseRows (tagged q),grouped (tagged q))

private theorem filter_partition {A : Type} (check : A → Bool) (xs : List A) :
    ((xs.filter check) ++ (xs.filter (fun x => !check x))).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons a tail ih =>
    cases eq : check a
    · simp only [List.filter_cons,eq,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
      exact (List.perm_middle ..).trans (ih.cons a)
    · simpa only [List.filter_cons,eq,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,List.cons_append] using ih.cons a

theorem layout_perm (q : Query) : (Distributed.formula (layout q)).Perm q.1 := by
  have flatten (bs : List Block) : (bs.map (List.map Prod.fst)).flatten = bs.flatten.map Prod.fst := by
    induction bs with
    | nil => rfl
    | cons b rest ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]
  let b := tagged q
  have arranged : (grouped b).flatten.Perm (privateRows b |>.map Prod.fst) := by
    unfold grouped
    rw [flatten]
    exact (components_cover (privateRows b)).map Prod.fst
  have original : b.map Prod.fst = q.1 := by simp [b,tagged,List.map_map,Function.comp_def]
  have partition := (filter_partition (fun row : Clause Nat × Clause Nat => row.2.isEmpty) b).map Prod.fst
  rw [List.map_append,original] at partition
  exact ((List.Perm.refl (baseRows b)).append arranged).trans partition

private theorem summary_shape {q : Query} {h : CNF Nat} (found : project q = some h) :
    (∀ r ∈ h,r.length ≤ 3) ∧ h.flatten ⊆ q.1.flatten := by
  unfold project projectReady at found
  split at found
  · rename_i check
    obtain rfl := Option.some.inj found
    have ready : rowsOK q = true ∧ bounded (packets q) = true := ((Bool.and_eq_true_iff.mp check).1 |> Bool.and_eq_true_iff.mp)
    have chosen {l : Literal Nat} (used : l ∈ guards (packets q)) : l ∈ q.1.flatten := by
      obtain ⟨p,hp,same⟩ := List.mem_map.mp (List.mem_dedup.mp used)
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      have test := List.all_eq_true.mp ready.1 r hr
      simp only [rowOK,Bool.and_eq_true,beq_iff_eq] at test
      obtain ⟨head,eq⟩ := List.length_eq_one_iff.mp test.1.1
      have equal : l = head := same.symm.trans (by simp [packet,eq])
      have discovered : head ∈ exposed q.2 r := by simp [eq]
      exact equal.symm ▸ List.mem_flatten.mpr ⟨r,hr,(List.mem_filter.mp discovered).1⟩
    cases verdict : Cslib.Complexity.TwoSAT.solve (payload (packets q))
    · have cap : (guards (packets q)).length ≤ 3 := of_decide_eq_true ready.2
      constructor
      · intro r used
        have eq : r = guards (packets q) := by simpa [summary,verdict] using used
        exact eq.symm ▸ cap
      · intro l used
        exact chosen (by simpa [summary,verdict] using used)
    · simp [summary,verdict]
  · cases found

def replace (q : Query) : CNF Nat :=
  match project q with
  | some h => if h.length < q.1.length then h else q.1
  | none => q.1

theorem replace_le (q : Query) : (replace q).length ≤ q.1.length := by
  unfold replace
  split
  · split
    · rename_i shorter
      exact shorter.le
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem replace_shape (q : Query) :
    (∀ r ∈ replace q,r ∈ q.1 ∨ r.length ≤ 3) ∧ (replace q).flatten ⊆ q.1.flatten := by
  unfold replace
  split
  · rename_i h eq
    split
    · exact ⟨fun r used => Or.inr ((summary_shape eq).1 r used),(summary_shape eq).2⟩
    · exact ⟨fun _ used => Or.inl used,List.Subset.refl _⟩
  · exact ⟨fun _ used => Or.inl used,List.Subset.refl _⟩

private theorem replace_forward (q : Query) (a : Nat → Bool) (yes : q.1.eval a = true) :
    (replace q).eval a = true := by
  unfold replace
  split
  · rename_i h eq
    split
    · exact (project_exact eq a).mpr ⟨a,yes,fun _ _ => rfl⟩
    · exact yes
  · exact yes

private theorem replace_extends (q : Query) (a : Nat → Bool) (yes : (replace q).eval a = true) :
    Projects q.1 q.2 a := by
  unfold replace at yes
  split at yes
  · rename_i h eq
    split at yes
    · exact (project_exact eq a).mp yes
    · exact ⟨a,yes,fun _ _ => rfl⟩
  · exact ⟨a,yes,fun _ _ => rfl⟩

def applyLayout (p : Network) : CNF Nat :=
  p.1 ++ p.2.flatMap (fun g => replace (g,Distributed.boundary p g))

def sweep (q : Query) : CNF Nat := applyLayout (layout q)

private theorem layout_eval (q : Query) (a : Nat → Bool) :
    (Distributed.formula (layout q)).eval a = true ↔ q.1.eval a = true := by
  simp only [CNF.eval_eq_true_iff,(layout_perm q).mem_iff]

theorem sweep_sat (q : Query) : (sweep q).Satisfiable ↔ q.1.Satisfiable := by
  change (applyLayout (layout q)).Satisfiable ↔ _
  let p := layout q
  constructor
  · rintro ⟨a,yes⟩
    have all : p.1.eval a = true ∧ ∀ g ∈ p.2, (replace (g,Distributed.boundary p g)).eval a = true := by
      simpa only [applyLayout,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff] using yes
    obtain ⟨b,model,_⟩ := (Distributed.glue (p := p) a).mp
      ⟨all.1,fun g h => replace_extends (g,Distributed.boundary p g) a (all.2 g h)⟩
    exact ⟨b,(layout_eval q b).mp model⟩
  · rintro ⟨a,yes⟩
    have all : p.1.eval a = true ∧ ∀ g ∈ p.2,g.eval a = true := by
      simpa only [Distributed.formula,CNF.eval_append,Bool.and_eq_true,List.flatten_eq_flatMap,
        CNF.eval_flatMap_eq_true_iff,id_eq] using (layout_eval q a).mpr yes
    refine ⟨a,?_⟩
    rw [applyLayout,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff]
    exact ⟨all.1,fun g h => replace_forward (g,Distributed.boundary p g) a (all.2 g h)⟩

theorem sweep_le (q : Query) : (sweep q).length ≤ q.1.length := by
  let p := layout q
  have sum (groups : List (CNF Nat)) :
      (groups.flatMap (fun g => replace (g,Distributed.boundary p g))).length ≤ groups.flatten.length := by
    induction groups with
    | nil => rfl
    | cons g tail ih =>
      simp only [List.flatMap_cons,List.flatten_cons,List.length_append]
      exact Nat.add_le_add (replace_le _) ih
  have bound : (sweep q).length ≤ (Distributed.formula p).length := by
    simpa only [sweep,p,applyLayout,Distributed.formula,List.length_append] using Nat.add_le_add_left (sum p.2) p.1.length
  exact bound.trans_eq (layout_perm q).length_eq

theorem sweep_shape (q : Query) :
    (∀ r ∈ sweep q,r ∈ q.1 ∨ r.length ≤ 3) ∧ (sweep q).flatten ⊆ q.1.flatten := by
  let p := layout q
  have base {r : Clause Nat} (used : r ∈ p.1) : r ∈ q.1 :=
    (layout_perm q).mem_iff.mp (List.mem_append_left _ used)
  have local_row (g : CNF Nat) (seen : g ∈ p.2) {r : Clause Nat} (used : r ∈ g) : r ∈ q.1 :=
    (layout_perm q).mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨g,seen,used⟩))
  constructor
  · intro r used
    change r ∈ p.1 ++ p.2.flatMap (fun g => replace (g,Distributed.boundary p g)) at used
    rcases List.mem_append.mp used with h | h
    · exact Or.inl (base h)
    · obtain ⟨g,seen,fromPart⟩ := List.mem_flatMap.mp h
      exact ((replace_shape _).1 r fromPart).imp (local_row g seen) id
  · intro l used
    change l ∈ (p.1 ++ p.2.flatMap (fun g => replace (g,Distributed.boundary p g))).flatten at used
    obtain ⟨r,hr,lit⟩ := List.mem_flatten.mp used
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_flatten.mpr ⟨r,base h,lit⟩
    · obtain ⟨g,seen,fromPart⟩ := List.mem_flatMap.mp h
      obtain ⟨orig,original,atom⟩ := List.mem_flatten.mp
        ((replace_shape (g,Distributed.boundary p g)).2 (List.mem_flatten.mpr ⟨r,fromPart,lit⟩))
      exact List.mem_flatten.mpr ⟨orig,local_row g seen original,atom⟩

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic
