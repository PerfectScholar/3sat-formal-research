import ResidualTernaryBoundaryBatchNative

/-! Use the same guard for arbitrarily many groups, projecting private names independently. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

abbrev Form := CNF Nat
abbrev Query := (State × Names) × Nat

def baseNames (q : Query) : Names := q.2 :: q.1.1.1.distinctVars

def fixedNames (q : Query) : Names := baseNames q ++ q.1.2

def held (q : Query) (b : Block) : Names := fixedNames q ++ bankNames (q.1.1.2.filter (· != b))

def border (q : Query) (b : Block) : Names := ((names b ++ baseNames q).dedup).filter (held q b).contains

def Own (q : Query) (b : Block) (v : Nat) : Prop := b ∈ q.1.1.2 ∧ v ∈ names b ∧ v ∉ held q b

def Outside (q : Query) (v : Nat) : Prop := ¬ ∃ b, Own q b v

theorem fixed_outside {q : Query} {v : Nat} (seen : v ∈ fixedNames q) : Outside q v := by
  rintro ⟨b,_,_,own⟩
  exact own (List.mem_append_left _ seen)

theorem guard_outside (q : Query) : Outside q q.2 :=
  fixed_outside (List.mem_append_left _ List.mem_cons_self)

theorem protected_outside {q : Query} {v : Nat} (seen : v ∈ q.1.2) : Outside q v :=
  fixed_outside (List.mem_append_right _ seen)

theorem frame_outside {q : Query} {v : Nat} (seen : v ∈ q.1.1.1.vars) : Outside q v :=
  fixed_outside (List.mem_append_left _ (List.mem_cons_of_mem _ (CNF.mem_distinctVars.mpr seen)))

private theorem owns_exclusive {q : Query} {b c : Block} {v : Nat} (own : Own q b v)
    (hc : c ∈ q.1.1.2) (reads : v ∈ names c) : b = c := by
  by_contra different
  have inOthers : c ∈ q.1.1.2.filter (· != b) := List.mem_filter.mpr ⟨hc,by simp [Ne.symm different]⟩
  exact own.2.2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,inOthers,reads⟩))

theorem border_spec {q : Query} {b : Block} {v : Nat} :
    v ∈ border q b ↔ (v ∈ names b ∨ v ∈ baseNames q) ∧ v ∈ held q b := by
  simp only [border,List.mem_filter,List.mem_dedup,List.mem_append,List.contains_iff_mem]

theorem border_outside {q : Query} {b : Block} (hb : b ∈ q.1.1.2) {v : Nat} (seen : v ∈ border q b) :
    Outside q v := by
  obtain ⟨scope,external⟩ := border_spec.mp seen
  rcases scope with ownRead | common
  · rintro ⟨c,owned⟩
    have eq := owns_exclusive owned hb ownRead
    exact owned.2.2 (eq.symm ▸ external)
  · exact fixed_outside (List.mem_append_left _ common)

def seed (q : Query) (p : Bool) : Form := [(q.2,p)] :: q.1.1.1

theorem seed_exact (q : Query) (p : Bool) (a : Assignment) : (seed q p).eval a = true ↔
    a q.2 = p ∧ q.1.1.1.eval a = true := by
  simp [seed,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem seed_binary {q : Query} (base : Binary q.1.1.1) (p : Bool) : Binary (seed q p) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | known
  · simp
  · exact base _ known

theorem seed_names (q : Query) (p : Bool) : (seed q p).vars ⊆ fixedNames q := by
  intro v hv
  obtain ⟨r,hr,d,hl⟩ := CNF.mem_vars.mp hv
  rcases List.mem_cons.mp hr with rfl | fromFrame
  · have chosen : (v,d) = (q.2,p) := List.mem_singleton.mp hl
    cases chosen
    exact List.mem_append_left _ List.mem_cons_self
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,fromFrame,d,hl⟩)))

def inspect (q : Query) (p : Bool) (b : Block) : Option Form := Wide.inspect ((seed q p,b),border q b)

theorem inspect_exact {q : Query} (valid : CheckedInput q.1.1) {b : Block} (hb : b ∈ q.1.1.2) {p : Bool}
    {g : Form} (checked : inspect q p b = some g) (a : Assignment) : g.eval a = true ↔
      ∃ t : Assignment, (seed q p).eval t = true ∧ Model b t ∧ ∀ v ∈ border q b, t v = a v :=
  Wide.inspect_exact (seed_binary valid.1 p) (valid.2 b hb).1 (valid.2 b hb).2 checked a

theorem inspect_binary {q : Query} {b : Block} {p : Bool} {g : Form} (checked : inspect q p b = some g) : Binary g := by
  rw [Wide.inspect_message checked]
  exact fun _ hr => (message_spec hr).1

theorem inspect_iff_binary {q : Query} (valid : CheckedInput q.1.1) {b : Block} (hb : b ∈ q.1.1.2) (p : Bool) :
    (inspect q p b).isSome = true ↔ ∃ g : Form, Binary g ∧ ∀ a, g.eval a = true ↔
      ∃ t : Assignment, (seed q p).eval t = true ∧ Model b t ∧ ∀ v ∈ border q b, t v = a v :=
  Wide.inspect_iff_binary (seed_binary valid.1 p) (valid.2 b hb).1 (valid.2 b hb).2

def checks (q : Query) (p : Bool) : List (Option Form) := q.1.1.2.map (inspect q p)

def arm (q : Query) (p : Bool) : Option Form :=
  let cs := checks q p
  if cs.all Option.isSome then some (seed q p ++ cs.flatMap (·.getD [])) else none

theorem arm_ready (q : Query) (p : Bool) : (arm q p).isSome = true ↔
    ∀ b ∈ q.1.1.2, (inspect q p b).isSome = true := by
  have law : (checks q p).all Option.isSome = true ↔ ∀ b ∈ q.1.1.2, (inspect q p b).isSome = true := by
    simp only [checks,List.all_eq_true,List.forall_mem_map]
  rw [← law]
  by_cases ok : (checks q p).all Option.isSome = true <;> simp [arm,ok]

theorem arm_spec {q : Query} {p : Bool} {g : Form} (checked : arm q p = some g) :
    g = seed q p ++ q.1.1.2.flatMap (fun b => (inspect q p b).getD []) ∧
      ∀ b ∈ q.1.1.2, ∃ d, inspect q p b = some d := by
  have ready := (arm_ready q p).mp (by simp [checked])
  have good : (checks q p).all Option.isSome = true := by simp only [checks,List.all_eq_true,List.forall_mem_map]; exact ready
  refine ⟨?_,fun b hb => Option.isSome_iff_exists.mp (ready b hb)⟩
  have eq : some (seed q p ++ (checks q p).flatMap (·.getD [])) = some g := by simpa only [arm,good,ite_true] using checked
  simpa only [checks,List.flatMap_map,Function.comp_apply] using (Option.some.inj eq).symm

theorem arm_binary {q : Query} (valid : CheckedInput q.1.1) {p : Bool} {g : Form} (checked : arm q p = some g) :
    Binary g := by
  obtain ⟨rfl,passes⟩ := arm_spec checked
  intro r hr
  rcases List.mem_append.mp hr with old | formed
  · exact seed_binary valid.1 p r old
  · obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp formed
    obtain ⟨d,hit⟩ := passes b hb
    rw [hit,Option.getD_some] at used
    exact inspect_binary hit r used

private theorem arm_values {q : Query} {p : Bool} {g : Form} (checked : arm q p = some g) (a : Assignment) :
    g.eval a = true ↔ (seed q p).eval a = true ∧ ∀ b ∈ q.1.1.2, ((inspect q p b).getD []).eval a = true := by
  rw [(arm_spec checked).1,CNF.eval_append,Bool.and_eq_true]
  simp only [CNF.eval_eq_true_iff,List.forall_mem_flatMap]

theorem arm_exact {q : Query} (valid : CheckedInput q.1.1) {p : Bool} {g : Form} (checked : arm q p = some g)
    (a : Assignment) : g.eval a = true ↔ a q.2 = p ∧
      ∃ t : Assignment, Holds q.1.1 t ∧ ∀ v, Outside q v → t v = a v := by
  classical
  have accepted := (arm_spec checked).2
  rw [arm_values checked]
  constructor
  · rintro ⟨front,all⟩
    have witnesses (b : Block) (hb : b ∈ q.1.1.2) :
        ∃ t : Assignment, (seed q p).eval t = true ∧ Model b t ∧ ∀ v ∈ border q b, t v = a v := by
      obtain ⟨d,ok⟩ := accepted b hb
      exact (inspect_exact valid hb ok a).mp (by simpa only [ok,Option.getD_some] using all b hb)
    let lift (b : Block) : Assignment := if note : b ∈ q.1.1.2 then Classical.choose (witnesses b note) else a
    have read (b : Block) (hb : b ∈ q.1.1.2) :=
      show (seed q p).eval (lift b) = true ∧ Model b (lift b) ∧ ∀ v ∈ border q b, lift b v = a v from by
        simpa only [lift,dite_eq_left hb] using Classical.choose_spec (witnesses b hb)
    let merged (v : Nat) := if h : ∃ b, Own q b v then lift (Classical.choose h) v else a v
    have keeps (v : Nat) (off : Outside q v) : merged v = a v := by simp only [merged,dite_eq_right off]
    have source := (seed_exact q p a).mp front
    refine ⟨source.1,merged,⟨?_,?_⟩,keeps⟩
    · exact (CNF.eval_congr fun v hv => keeps v (frame_outside hv)).trans source.2
    · intro b hb
      have copying (v : Nat) (hv : v ∈ bankNames [b]) : merged v = lift b v := by
        have used : v ∈ names b := by simpa [bankNames] using hv
        by_cases ext : v ∈ held q b
        · have border' := border_spec.mpr ⟨Or.inl used,ext⟩
          exact (keeps v (border_outside hb border')).trans ((read b hb).2.2 v border').symm
        · have witness : ∃ b, Own q b v := ⟨b,hb,used,ext⟩
          have who := owns_exclusive (Classical.choose_spec witness) hb used
          simp only [merged,dite_eq_left witness,who]
      exact (block_agrees (List.mem_cons_self : b ∈ [b]) copying).mpr (read b hb).2.1
  · rintro ⟨bit,t,⟨base,groups⟩,same⟩
    have seedModel : (seed q p).eval t = true := (seed_exact q p t).mpr
      ⟨(same _ (guard_outside q)).trans bit,base⟩
    have outer : q.1.1.1.eval a = true := (CNF.eval_congr fun v hv => same v (frame_outside hv)) ▸ base
    refine ⟨(seed_exact q p a).mpr ⟨bit,outer⟩,?_⟩
    intro b hb
    obtain ⟨d,ok⟩ := accepted b hb
    rw [ok,Option.getD_some]
    exact (inspect_exact valid hb ok a).mpr ⟨t,seedModel,groups b hb,fun v hv => same v (border_outside hb hv)⟩

def merge (q : Query) : Option Block := (arm q false).bind fun g => (arm q true).map (g,·)

theorem merge_spec {q : Query} {b : Block} (checked : merge q = some b) :
    arm q false = some b.1 ∧ arm q true = some b.2 := by
  cases f : arm q false <;> cases t : arm q true <;> simp [merge,f,t] at checked ⊢
  exact ⟨congrArg Prod.fst checked,congrArg Prod.snd checked⟩

theorem merge_ready (q : Query) : (merge q).isSome = true ↔
    ∀ p : Bool, ∀ b ∈ q.1.1.2, (inspect q p b).isSome = true := by
  have both : (merge q).isSome = true ↔ (arm q false).isSome = true ∧ (arm q true).isSome = true := by
    cases lo : arm q false <;> cases hi : arm q true <;> simp [merge,lo,hi]
  constructor
  · intro ok p
    cases p
    · exact (arm_ready q false).mp (both.mp ok).1
    · exact (arm_ready q true).mp (both.mp ok).2
  · intro all
    exact both.mpr ⟨(arm_ready q false).mpr (all false),(arm_ready q true).mpr (all true)⟩

theorem merge_exact {q : Query} (valid : CheckedInput q.1.1) {b : Block} (checked : merge q = some b)
    (a : Assignment) : Model b a ↔ ∃ t : Assignment, Holds q.1.1 t ∧ ∀ v, Outside q v → t v = a v := by
  obtain ⟨lo,hi⟩ := merge_spec checked
  change b.1.eval a = true ∨ b.2.eval a = true ↔ _
  rw [arm_exact valid lo a,arm_exact valid hi a]
  cases a q.2 <;> simp

theorem merge_binary {q : Query} (valid : CheckedInput q.1.1) {b : Block} (checked : merge q = some b) :
    Binary b.1 ∧ Binary b.2 := by
  obtain ⟨lo,hi⟩ := merge_spec checked
  exact ⟨arm_binary valid lo,arm_binary valid hi⟩

theorem scan_budget (q : Query) : (checks q false).length + (checks q true).length = 2*q.1.1.2.length := by
  simp [checks,Nat.two_mul]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard
