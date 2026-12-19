import ResidualGuardedParityDelayedSyndromeTarget

/-! Check whether a local option extends simultaneously to each bounded cluster. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters

open AffineRows (Equations)
open Cofactor (Assignment)
open Cslib.Logic.PL Cslib.Complexity

def packs : Nat → Body → List Body
  | 0, _ => [[]]
  | k+1, fs => fs.flatMap fun f => (packs k fs).map (f :: ·)

theorem mem_packs {k : Nat} {fs cs : Body} (seen : cs ∈ packs k fs) :
    cs.length = k ∧ cs ⊆ fs := by
  induction k generalizing cs with
  | zero =>
    obtain rfl : cs = [] := by simpa [packs] using seen
    simp
  | succ k ih =>
    obtain ⟨f,hf,whereTail⟩ := List.mem_flatMap.mp seen
    obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp whereTail
    obtain ⟨length,sub⟩ := ih hd
    exact ⟨by simp [length],fun _ hx => (List.mem_cons.mp hx).elim (· ▸ hf) (fun hx => sub hx)⟩

theorem mem_packs_iff {k : Nat} {fs cs : Body} :
    cs ∈ packs k fs ↔ cs.length = k ∧ cs ⊆ fs := by
  refine ⟨mem_packs,?_⟩
  rintro ⟨len,sub⟩
  subst k
  induction cs with
  | nil => exact List.mem_cons_self
  | cons f ds ih =>
    exact List.mem_flatMap.mpr ⟨f,sub List.mem_cons_self,
      List.mem_map_of_mem (ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)))⟩

theorem packs_length (k : Nat) (fs : Body) : (packs k fs).length = fs.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [packs,List.length_flatMap,ih,List.sum_replicate,Nat.pow_succ,Nat.mul_comm]

def compatible (B : Equations) : Body → Bool
  | [] => XORSAT.solve B
  | f::fs => f.2.any fun F => compatible (B++F) fs

private theorem append_holds (B F : Equations) (a : Assignment) :
    (B++F).Holds a ↔ B.Holds a ∧ F.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

theorem compatible_exact (B : Equations) (cs : Body) :
    compatible B cs = true ↔ ∃ a, B.Holds a ∧ Holds cs a := by
  induction cs generalizing B with
  | nil => simpa [compatible,Holds,XORSAT.Satisfiable] using (XORSAT.solve_eq_true_iff B)
  | cons f cs ih =>
    constructor
    · intro yes
      obtain ⟨F,hF,supported⟩ := List.any_eq_true.mp yes
      obtain ⟨a,both,rest⟩ := (ih _).mp supported
      obtain ⟨guard,pick⟩ := (append_holds ..).mp both
      exact ⟨a,guard,fun g hg => (List.mem_cons.mp hg).elim (fun e => e ▸ ⟨F,hF,pick⟩) (rest g)⟩
    · rintro ⟨a,guard,body⟩
      obtain ⟨F,hF,pick⟩ := body f List.mem_cons_self
      exact List.any_eq_true.mpr ⟨F,hF,(ih _).mpr
        ⟨a,(append_holds ..).mpr ⟨guard,pick⟩,fun g hg => body g (List.mem_cons_of_mem _ hg)⟩⟩

def supported (k : Nat) (B : Equations) (fs : Body) (F : Equations) : Bool :=
  (packs k fs).all (compatible (B++F))

theorem supported_exact (k : Nat) (B : Equations) (fs : Body) (F : Equations) :
    supported k B fs F = true ↔
      ∀ cs : Body, cs.length = k → cs ⊆ fs →
        ∃ a, B.Holds a ∧ F.Holds a ∧ Holds cs a := by
  unfold supported
  rw [List.all_eq_true]
  constructor
  · intro yes cs len sub
    obtain ⟨a,both,model⟩ := (compatible_exact ..).mp (yes cs (mem_packs_iff.mpr ⟨len,sub⟩))
    exact ⟨a,(append_holds ..).mp both |>.1,(append_holds ..).mp both |>.2,model⟩
  · intro witnesses cs seen
    obtain ⟨len,sub⟩ := mem_packs seen
    obtain ⟨a,guard,pin,model⟩ := witnesses cs len sub
    exact (compatible_exact ..).mpr ⟨a,(append_holds ..).mpr ⟨guard,pin⟩,model⟩

def filterOptions (k : Nat) (B : Equations) (fs : Body) (f : Factor) : Factor :=
  (f.1,f.2.filter (supported k B fs))

def prune (k : Nat) (G : Equations) (fs : Body) : Body :=
  fs.map (filterOptions k (Target.context G fs) fs)

theorem prune_valid (k : Nat) (G : Equations) (fs : Body) (well : Valid fs) :
    Valid (prune k G fs) := by
  refine ⟨?_,List.pairwise_map.mpr well.2⟩
  intro f hf F hF
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact well.1 g hg F (List.mem_filter.mp hF).1

theorem prune_exact (k : Nat) (G : Equations) (fs : Body) (a : Assignment) :
    G.Holds a ∧ Holds (prune k G fs) a ↔ G.Holds a ∧ Holds fs a := by
  constructor
  · rintro ⟨guard,model⟩
    exact ⟨guard,fun f hf => by
      obtain ⟨F,hF,ok⟩ := model _ (List.mem_map_of_mem hf)
      exact ⟨F,(List.mem_filter.mp hF).1,ok⟩⟩
  · rintro ⟨guard,model⟩
    refine ⟨guard,?_⟩
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨F,hF,ok⟩ := model g hg
    have supportedHere := (supported_exact k (Target.context G fs) fs F).mpr
      (fun _ _ sub => ⟨a,Target.context_holds guard model,ok,fun f h => model f (sub h)⟩)
    exact ⟨F,List.mem_filter.mpr ⟨hF,supportedHere⟩,ok⟩

theorem prune_fixed_of_supported (k : Nat) (G : Equations) (fs : Body)
    (onList : ∀ f ∈ fs, ∀ F ∈ f.2, supported k (Target.context G fs) fs F = true) :
    prune k G fs = fs := by
  unfold prune
  conv => rhs; rw [← List.map_id fs]
  apply List.map_congr_left
  intro f hf
  exact Prod.ext rfl (List.filter_eq_self.mpr (onList f hf))

theorem prune_zero (G : Equations) (fs : Body) : prune 0 G fs = Target.prune G fs := by
  have zeroTest (B : Equations) : supported 0 B fs = fun F => XORSAT.solve (B++F) := by
    funext F
    simp [supported,packs,compatible]
  unfold prune filterOptions Target.prune Target.filterOptions
  rw [zeroTest]

private theorem filter_counts (p : Equations → Bool) (fs : Body) :
    let next := fs.map (fun f => ((f.1,f.2.filter p) : Factor))
    Target.choices next ≤ Target.choices fs ∧
      (Target.choices next = Target.choices fs → next = fs) := by
  induction fs with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons f fs ih =>
    dsimp only at ih ⊢
    have head := List.filter_sublist (p := p) (l := f.2)
    change (f.2.filter p).length + Target.choices _ ≤ f.2.length + Target.choices fs ∧ _
    refine ⟨Nat.add_le_add head.length_le ih.1,?_⟩
    intro eq
    change (f.2.filter p).length + Target.choices (fs.map _) = f.2.length + Target.choices fs at eq
    have bound := ih.1
    have first := head.length_le
    have eqHead : (f.2.filter p).length = f.2.length := by omega
    have eqTail : Target.choices (fs.map (fun f => ((f.1,f.2.filter p) : Factor))) = Target.choices fs := by omega
    exact congrArg₂ List.cons (Prod.ext rfl (head.eq_of_length eqHead)) (ih.2 eqTail)

theorem prune_count (k : Nat) (G : Equations) (fs : Body) :
    Target.choices (prune k G fs) ≤ Target.choices fs :=
  (filter_counts (supported k (Target.context G fs) fs) fs).1

theorem prune_fixed (k : Nat) (G : Equations) (fs : Body)
    (stopped : ¬ Target.choices (prune k G fs) < Target.choices fs) : prune k G fs = fs :=
  (filter_counts (supported k (Target.context G fs) fs) fs).2
    (Nat.le_antisymm (prune_count k G fs) (Nat.le_of_not_gt stopped))

/-- A fixed number of passes is sufficient because every changing pass removes an option. -/
def close (k : Nat) (G : Equations) (fs : Body) : Body :=
  (prune k G)^[Target.choices fs] fs

private theorem iterate_exact (k : Nat) (G : Equations) (fs : Body) (a : Assignment) (i : Nat) :
    G.Holds a ∧ Holds ((prune k G)^[i] fs) a ↔ G.Holds a ∧ Holds fs a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (prune_exact ..).trans ih

theorem close_exact (k : Nat) (G : Equations) (fs : Body) (a : Assignment) :
    G.Holds a ∧ Holds (close k G fs) a ↔ G.Holds a ∧ Holds fs a :=
  iterate_exact k G fs a _

theorem close_valid (k : Nat) (G : Equations) (fs : Body) (well : Valid fs) : Valid (close k G fs) := by
  unfold close
  generalize Target.choices fs = i
  induction i with
  | zero => exact well
  | succ i ih => rw [Function.iterate_succ_apply']; exact prune_valid _ _ _ ih

private theorem iterate_fixed (k : Nat) (G : Equations) (fs : Body) (i : Nat)
    (fixed : prune k G fs = fs) : (prune k G)^[i] fs = fs := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem close_eq_self (k : Nat) (G : Equations) (fs : Body)
    (fixed : prune k G fs = fs) : close k G fs = fs :=
  iterate_fixed k G fs _ fixed

theorem iterate_fixed_of_count (k : Nat) (G : Equations) (i : Nat) (fs : Body)
    (enough : Target.choices fs ≤ i) :
    prune k G ((prune k G)^[i] fs) = (prune k G)^[i] fs := by
  induction i generalizing fs with
  | zero =>
    change prune k G fs = fs
    apply prune_fixed
    have count := prune_count k G fs
    omega
  | succ i ih =>
    by_cases less : Target.choices (prune k G fs) < Target.choices fs
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)
    · have fixed := prune_fixed k G fs less
      rw [iterate_fixed k G fs _ fixed,fixed]

theorem close_fixed (k : Nat) (G : Equations) (fs : Body) :
    prune k G (close k G fs) = close k G fs :=
  iterate_fixed_of_count k G _ fs (Nat.le_refl _)

theorem close_length (k : Nat) (G : Equations) (fs : Body) :
    (close k G fs).length = fs.length := by
  unfold close
  generalize Target.choices fs = i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',prune,List.length_map,ih]

def probe (k : Nat) (G : Equations) (fs : Body) : Option Bool :=
  Target.probe G (close k G fs)

theorem probe_exact (k : Nat) (G : Equations) (fs : Body) {b : Bool}
    (found : probe k G fs = some b) : b = true ↔ ∃ a, G.Holds a ∧ Holds fs a :=
  (Target.probe_exact _ _ found).trans (exists_congr (close_exact k G fs))

theorem probe_full_refutes (G : Equations) (fs : Body) (nonempty : fs ≠ [])
    (unsat : ¬ ∃ a, G.Holds a ∧ Holds fs a) : probe fs.length G fs = some false := by
  let k := fs.length
  let q := close k G fs
  have len : q.length = k := close_length k G fs
  have still : q ≠ [] := by
    intro empty
    apply nonempty
    apply List.length_eq_zero_iff.mp
    exact len.symm.trans (by simp [empty])
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil q still
  have fixed := close_fixed k G fs
  change q.map (filterOptions k (Target.context G q) q) = q at fixed
  have same : filterOptions k (Target.context G q) q g = g :=
    List.map_inj_left.mp (fixed.trans (List.map_id q).symm) g hg
  have emptyOptions : g.2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro F hF
    have kept : F ∈ (filterOptions k (Target.context G q) q g).2 := by rw [same]; exact hF
    have test := (List.mem_filter.mp kept).2
    obtain ⟨a,ctx,_,model⟩ := (supported_exact ..).mp test q len (fun _ h => h)
    have guard : G.Holds a := fun e he => ctx e (List.mem_append_left _ he)
    exact unsat ⟨a,(close_exact k G fs a).mp ⟨guard,model⟩⟩
  have fails : q.any (fun f => f.2.isEmpty) = true := List.any_eq_true.mpr ⟨g,hg,by rw [emptyOptions]; rfl⟩
  change Target.probe G q = some false
  simp only [Target.probe,fails,Bool.or_true,ite_true]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters.close_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters.close_fixed
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Clusters.probe_full_refutes
