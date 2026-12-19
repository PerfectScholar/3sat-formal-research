import ResidualTernarySharedControlsCNF

/-! Check selector opposition relative to a binary background. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.Unate (flip eval_flip)

def cubes (r : Row) (bit : Bool) : List (Clause Nat) :=
  let (x,y,z) := r.1
  if bit ^^ r.2.2 then [[flip y,z],[flip y,x],[flip z,x]] else [[flip x,y,flip z]]

theorem cubes_budget (r : Row) (bit : Bool) :
    (cubes r bit).length ≤ 3 ∧ ∀ c ∈ cubes r bit, c.length ≤ 3 := by
  obtain ⟨⟨x,y,z⟩,g,t⟩ := r
  cases h : bit ^^ t <;> simp [cubes,h]

private theorem other_phase (bit t : Bool) : ((!bit) ^^ t) = !(bit ^^ t) := by
  cases bit <;> cases t <;> rfl

theorem cubes_exact (r : Row) (bit : Bool) (a : Nat → Bool) :
    force (value a r.1) r.2.2 bit = true ↔
      ∃ c ∈ cubes r bit, ∀ l ∈ c, l.eval a = true := by
  obtain ⟨⟨x,y,z⟩,g,t⟩ := r
  have eq : ((cubes ((x,y,z),g,t) bit).any fun c => c.all (Literal.eval a)) =
      force (value a (x,y,z)) t bit := by
    rw [force,other_phase]
    cases h : bit ^^ t <;>
      simp only [cubes,h,Bool.false_eq_true,ite_false,ite_true,List.any_cons,List.any_nil,List.all_cons,
        List.all_nil,Bool.or_false,Bool.and_true,eval_flip,value,allowed] <;>
      generalize x.eval a = u <;> generalize y.eval a = v <;> generalize z.eval a = w <;>
      cases u <;> cases v <;> cases w <;> rfl
  rw [← eq]
  simp only [List.any_eq_true,List.all_eq_true]

def pinned (b : CNF Nat) (c d : Clause Nat) : CNF Nat :=
  b ++ (c ++ d).map fun l => [l]

theorem pinned_exact (b : CNF Nat) (c d : Clause Nat) (a : Nat → Bool) :
    (pinned b c d).eval a = true ↔ b.eval a = true ∧
      (∀ l ∈ c, l.eval a = true) ∧ (∀ l ∈ d, l.eval a = true) := by
  simp only [pinned,CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff,List.forall_mem_map,
    List.forall_mem_append,Clause.eval_cons,Clause.eval_nil,Bool.or_false]

theorem pinned_width {b : CNF Nat} (short : ∀ c ∈ b, c.length ≤ 2) (c d : Clause Nat) :
    ∀ r ∈ pinned b c d, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with base | assumptions
  · exact short r base
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp assumptions
    simp

def risk (b : CNF Nat) (r s : Row) : Bool :=
  (cubes r false).any fun c => (cubes s true).any fun d => TwoSAT.solve (pinned b c d)

theorem risk_budget (r s : Row) : (cubes r false).length * (cubes s true).length ≤ 9 :=
  Nat.mul_le_mul (cubes_budget r false).1 (cubes_budget s true).1

theorem risk_exact {b : CNF Nat} (short : ∀ c ∈ b, c.length ≤ 2) (r s : Row) :
    risk b r s = true ↔ ∃ a : Nat → Bool, b.eval a = true ∧
      force (value a r.1) r.2.2 false = true ∧ force (value a s.1) s.2.2 true = true := by
  simp only [risk,List.any_eq_true,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  constructor
  · rintro ⟨c,hc,d,hd,_,a,ha⟩
    obtain ⟨base,left,right⟩ := (pinned_exact b c d a).mp ha
    exact ⟨a,base,(cubes_exact r false a).mpr ⟨c,hc,left⟩,(cubes_exact s true a).mpr ⟨d,hd,right⟩⟩
  · rintro ⟨a,base,left,right⟩
    obtain ⟨c,hc,lc⟩ := (cubes_exact r false a).mp left
    obtain ⟨d,hd,rc⟩ := (cubes_exact s true a).mp right
    exact ⟨c,hc,d,hd,pinned_width short c d,a,(pinned_exact b c d a).mpr ⟨base,lc,rc⟩⟩

theorem risk_empty (r s : Row) : risk [] r s = pairRisk r s := by
  apply Bool.eq_iff_iff.mpr
  rw [risk_exact (by simp),pairRisk_iff]
  simp

def safeIn (b : CNF Nat) (f : Input) : Bool :=
  f.all fun r => f.all fun s => (r.2.1 != s.2.1) || !(risk b r s)

theorem safeIn_exact {b : CNF Nat} (short : ∀ c ∈ b, c.length ≤ 2) (f : Input) :
    safeIn b f = true ↔ ∀ a, b.eval a = true → Compatible f a := by
  constructor
  · intro ok a base r hr s hs group left right
    have same := List.all_eq_true.mp (List.all_eq_true.mp ok r hr) s hs
    simp [group,(risk_exact short r s).mpr ⟨a,base,left,right⟩] at same
  · intro exact'
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hs
    by_cases group : r.2.1 = s.2.1
    · simp only [group,bne_self_eq_false,Bool.false_or,Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro opposes
      obtain ⟨a,base,left,right⟩ := (risk_exact short r s).mp opposes
      exact exact' a base r hr s hs group left right
    · simp [group]

theorem safeIn_retains {b : CNF Nat} (short : ∀ c ∈ b, c.length ≤ 2) {f : Input} (old : safe f = true) :
    safeIn b f = true :=
  (safeIn_exact short f).mpr fun a _ => (safe_iff f).mp old a

def binary (f : Input) : CNF Nat :=
  ((source f).map List.dedup).filter fun c => decide (c.length ≤ 2)

theorem binary_width (f : Input) : ∀ c ∈ binary f, c.length ≤ 2 :=
  fun _ hc => decide_eq_true_eq.mp (List.mem_filter.mp hc).2

theorem binary_entailed (f : Input) (a : Nat → Bool) (model : (source f).eval a = true) :
    (binary f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  simpa only [Clause.eval_eq_true_iff,List.mem_dedup] using (CNF.eval_eq_true_iff ..).mp model d hd

theorem binary_projection (f : Input) (ok : safeIn (binary f) f = true) (a : Nat → Bool) :
    (∃ control, (specialize f control).eval a = true) ↔ (source f).eval a = true := by
  rw [projection]
  exact ⟨And.left,fun sat => ⟨sat,(safeIn_exact (binary_width f) f).mp ok a (binary_entailed f a sat)⟩⟩

def decideUsing (k : Nat) (f : Input) : Option Bool :=
  if safeIn (binary f) f && within k f then some (decideWords k f) else none

theorem decideUsing_exact (k : Nat) (f : Input) {b : Bool} (answer : decideUsing k f = some b) :
    b = true ↔ (source f).Satisfiable := by
  have guard : (safeIn (binary f) f && within k f) = true := by
    by_contra bad
    rw [decideUsing,ite_eq_right bad] at answer
    cases answer
  obtain ⟨clear,fits⟩ := Bool.and_eq_true_iff.mp guard
  rw [decideUsing,ite_eq_left guard] at answer
  rw [← Option.some.inj answer,words_exact k f fits]
  exact exists_congr fun a => binary_projection f clear a

theorem decideUsing_retains (k : Nat) (f : Input) {b : Bool} (answer : decideGrouped k f = some b) :
    decideUsing k f = some b := by
  have old : (safe f && within k f) = true := by
    by_contra bad
    rw [decideGrouped,ite_eq_right bad] at answer
    cases answer
  obtain ⟨clear,fits⟩ := Bool.and_eq_true_iff.mp old
  have context := safeIn_retains (binary_width f) clear
  rw [decideUsing,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨context,fits⟩)]
  simpa only [decideGrouped,ite_eq_left old] using answer

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context
