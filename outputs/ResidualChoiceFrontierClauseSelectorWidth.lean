import ResidualChoiceFrontierClauseSelectorNative

/-! Bounded input factor arity does not bound the arity of an exact helper projection. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.ClauseSelector

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open SemanticScope (overwrite)

private theorem three_width (f : CNF Nat) : ∀ c ∈ toThreeSAT f,c.length ≤ 3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa using CNF.length_le_three_of_mem_to3CNF hd

theorem normalized_pointwise (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool,(toThreeSAT f).eval b = true ∧
      ∀ v,b (splitVarToNat (.inl v)) = a v := by
  classical
  constructor
  · intro yes
    let s := f.to3CNFAssignment a
    let b := Function.extend splitVarToNat s (fun _ => false)
    have recover (v : Nat ⊕ (Nat × Nat)) : b (splitVarToNat v) = s v :=
      splitVarToNat_injective.extend_apply s (fun _ => false) v
    have eq : b ∘ splitVarToNat = s := funext recover
    have valid : (toThreeSAT f).eval b = true := by
      rw [toThreeSAT,CNF.eval_relabel,eq]
      exact CNF.eval_to3CNF_to3CNFAssignment yes
    exact ⟨b,valid,fun v => recover (.inl v)⟩
  · rintro ⟨b,valid,recover⟩
    have yes : f.to3CNF.eval (b ∘ splitVarToNat) = true := by
      rwa [toThreeSAT,CNF.eval_relabel] at valid
    have eq : (b ∘ splitVarToNat) ∘ Sum.inl = a := funext recover
    have source := CNF.eval_comp_inl_of_eval_to3CNF yes
    rwa [eq] at source

def general (f : CNF Nat) : Network := compile (toThreeSAT f)

theorem general_rank (f : CNF Nat) : ∀ t ∈ general f,t.1.length ≤ 2 := compile_rank _

theorem general_poly : ComputableInPolyTime general encCNF encNetwork :=
  compile_poly.comp computableInPolyTime_toThreeSAT

def originalName (v : Nat) : Nat := truthName (splitVarToNat (.inl v))

theorem originalName_eq (v : Nat) : originalName v = 4*v := by
  unfold originalName truthName splitVarToNat
  change 2*(2*v) = 4*v
  omega

def original (a : Assignment) (v : Nat) : Bool := truth (a (originalName v))

theorem general_pointwise (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Assignment,Holds (general f) b ∧ original b = a := by
  rw [normalized_pointwise]
  constructor
  · rintro ⟨b,valid,eq⟩
    obtain ⟨x,good,reads⟩ := (compile_pointwise (three_width f) b).mp valid
    exact ⟨x,good,funext fun v => congrFun reads (splitVarToNat (.inl v)) |>.trans (eq v)⟩
  · rintro ⟨b,good,eq⟩
    exact ⟨readTruth b,compile_reads good,fun v => congrFun eq v⟩

def wideClause (n : Nat) : CNF Nat := [(List.range n).map fun v => (v,true)]
def visible (n : Nat) : List Nat := (List.range n).map originalName

def Projected (n : Nat) (a : Assignment) : Prop :=
  ∃ b, Holds (general (wideClause n)) b ∧ ∀ v ∈ visible n,truth (b v) = truth (a v)

private theorem wide_truth (n : Nat) (a : Assignment) :
    (wideClause n).eval (original a) = true ↔ ∃ v ∈ visible n,truth (a v) = true := by
  let clause : Clause Nat := (List.range n).map fun v => (v,true)
  have head : (wideClause n).eval (original a) = true ↔ clause.eval (original a) = true := by
    simp [wideClause,clause,CNF.eval_cons,CNF.eval_nil]
  rw [head]
  constructor
  · intro valid
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp valid
    obtain ⟨v,used,rfl⟩ := List.mem_map.mp hl
    exact ⟨originalName v,List.mem_map_of_mem used,yes⟩
  · rintro ⟨x,used,yes⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),List.mem_map_of_mem hv,yes⟩

theorem projection_exact (n : Nat) (a : Assignment) :
    Projected n a ↔ ∃ v ∈ visible n,truth (a v) = true := by
  constructor
  · rintro ⟨b,hb,same⟩
    have yes := (general_pointwise (wideClause n) (original b)).mpr ⟨b,hb,rfl⟩
    obtain ⟨v,hv,on⟩ := (wide_truth n b).mp yes
    exact ⟨v,hv,(same v hv).symm.trans on⟩
  · intro yes
    obtain ⟨b,hb,same⟩ := (general_pointwise (wideClause n) (original a)).mp ((wide_truth n a).mpr yes)
    refine ⟨b,hb,?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact congrFun same i

private theorem visible_nodup (n : Nat) : (visible n).Nodup := by
  apply List.nodup_range.map
  intro x y same
  rw [originalName_eq,originalName_eq] at same
  omega

theorem projection_requires_width (n : Nat) (ts : Network)
    (exactNet : ∀ a,Holds ts a ↔ Projected n a) : ∃ t ∈ ts,n ≤ t.1.length := by
  classical
  by_contra no
  let zero : Assignment := fun _ => some false
  have out : ¬ Projected n zero := by simp [projection_exact,truth,zero]
  apply out
  apply (exactNet zero).mp
  intro t used
  have short : t.1.length < n := by
    apply Nat.lt_of_not_ge
    exact fun h => no ⟨t,used,h⟩
  have missing : ∃ v ∈ visible n,v ∉ t.1 := by
    by_contra all
    push Not at all
    have bound := (visible_nodup n).length_le_of_subset all
    have size : (visible n).length = n := by simp [visible]
    omega
  obtain ⟨v,hv,outside⟩ := missing
  let bit := overwrite zero v (some true)
  have good : Projected n bit := (projection_exact n bit).mpr ⟨v,hv,by simp [bit,overwrite,truth]⟩
  have fixed : eval t zero = eval t bit := by
    apply eval_congr
    intro u hu
    have ne : u ≠ v := fun eq => outside (eq ▸ hu)
    simp [bit,overwrite,ne]
  exact fixed.trans ((exactNet bit).mpr good t used)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.ClauseSelector
