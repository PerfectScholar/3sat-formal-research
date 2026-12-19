import ResidualRupTransfer

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

open KernelRup (Holds Lit Row TrueOn)

structure Rule where
  lastParent : Nat
  transfer : Transfer
  deriving DecidableEq

structure CertifiedRule (db : RupChunks.Database) where
  rule : Rule
  sound : ∀ {a : Nat → Bool}, (∀ j ≤ rule.lastParent, Holds a (db j)) → rule.transfer.Sound a

def pairRule (db : RupChunks.Database) (x y : Nat × Lit) : Rule :=
  ⟨max x.1 y.1, (Transfer.unit (db x.1) x.2).thenDo (Transfer.unit (db y.1) y.2)⟩

def certifyPair (db : RupChunks.Database) (x y : Nat × Lit) (rule : Rule)
    (eq : pairRule db x y = rule) : CertifiedRule db := by
  refine ⟨rule, ?_⟩
  subst rule
  intro a known
  exact (Transfer.unit_sound x.2 (known _ (Nat.le_max_left ..))).thenDo
    (Transfer.unit_sound y.2 (known _ (Nat.le_max_right ..)))

private def emptyRule (db : RupChunks.Database) : CertifiedRule db :=
  ⟨⟨0, Transfer.empty⟩, by intros; simp [Transfer.Sound, Transfer.empty]⟩

inductive RuleTree (db : RupChunks.Database) where
  | empty
  | node (key : Nat) (entry : CertifiedRule db) (left right : RuleTree db)

def RuleTree.get {db : RupChunks.Database} (key : Nat) : RuleTree db → CertifiedRule db
  | .empty => emptyRule db
  | .node tag entry left right =>
      if key = tag then entry else if key < tag then get key left else get key right

inductive Use where
  | single (parent : Nat) (pivot : Lit)
  | shared (key : Nat)

def Use.rule {db : RupChunks.Database} (table : RuleTree db) : Use → CertifiedRule db
  | .single parent pivot => ⟨⟨parent, Transfer.unit (db parent) pivot⟩,
      fun h => Transfer.unit_sound pivot (h parent (Nat.le_refl _))⟩
  | .shared key => table.get key

def supply (facts : Trie) : Row → Trie
  | [] => facts
  | l :: rest => block (supply facts rest) l

theorem blockedAt_supply (facts : Trie) (offered : Row) (l : Lit) :
    blockedAt (supply facts offered) l = true ↔ blockedAt facts l = true ∨ l ∈ offered := by
  induction offered with
  | nil => simp [supply]
  | cons head tail ih =>
    simp only [supply, blockedAt_block, ih, List.mem_cons]
    tauto

def verifyUses {db : RupChunks.Database} (table : RuleTree db) (id : Nat) (conflict : Row)
    (facts : Trie) : List Use → Bool
  | [] => conflict.all (blockedAt facts)
  | use :: rest =>
      let r := (use.rule table).rule
      (r.lastParent < id) && (r.transfer.need.all (blockedAt facts)) &&
        verifyUses table id conflict (supply facts r.transfer.give) rest

theorem verifyUses_false {db : RupChunks.Database} {table : RuleTree db} {id : Nat}
    {conflict : Row} {facts : Trie} {uses : List Use} {a : Nat → Bool}
    (checked : verifyUses table id conflict facts uses = true)
    (off : Blocked a facts) (prior : ∀ j < id, Holds a (db j)) (hit : Holds a conflict) : False := by
  induction uses generalizing facts with
  | nil =>
    obtain ⟨l, h, on⟩ := hit
    exact off l (List.all_eq_true.mp checked l h) on
  | cons use rest ih =>
    let c := use.rule table
    obtain ⟨both, restPass⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨order, ready⟩ := Bool.and_eq_true_iff.mp both
    have offNeed : c.rule.transfer.admits (fun l => ¬ TrueOn a l) :=
      fun l h => off l (List.all_eq_true.mp ready l h)
    have offGive := c.sound (a := a)
      (fun j h => prior j (Nat.lt_of_le_of_lt h (of_decide_eq_true order))) offNeed
    exact ih restPass (fun l h => (blockedAt_supply .. |>.mp h).elim (off l) (offGive l))

structure SharedStep where
  uses : List Use
  conflict : Nat

def checkSharedStep {db : RupChunks.Database} (table : RuleTree db) (id : Nat)
    (step : SharedStep) : Bool :=
  (step.conflict < id) && verifyUses table id (db step.conflict) (initial (db id)) step.uses

theorem checkSharedStep_sound {db : RupChunks.Database} {table : RuleTree db} {id : Nat}
    {step : SharedStep} {a : Nat → Bool} (checked : checkSharedStep table id step = true)
    (prior : ∀ j < id, Holds a (db j)) : Holds a (db id) := by
  obtain ⟨order, pass⟩ := Bool.and_eq_true_iff.mp checked
  classical
  by_contra denied
  exact verifyUses_false pass (fun l saw on => denied ⟨l, initial_blocks.mp saw, on⟩) prior
    (prior _ (of_decide_eq_true order))

def checkShared {db : RupChunks.Database} (table : RuleTree db) (start : Nat) : List SharedStep → Bool
  | [] => true
  | step :: rest => checkSharedStep table start step && checkShared table (start + 1) rest

theorem checkShared_advances {db : RupChunks.Database} {table : RuleTree db} {start : Nat}
    {steps : List SharedStep} (checked : checkShared table start steps = true) :
    PivotRup.Advances db start (start + steps.length) := by
  intro a old
  induction steps generalizing start with
  | nil => simpa using old
  | cons step rest ih =>
    obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp checked
    have next := checkSharedStep_sound first old
    have larger (j : Nat) (before : j < start + 1) : Holds a (db j) := by
      by_cases same : j = start
      · exact same ▸ next
      · exact old j (by omega)
    intro j before
    exact ih later larger j (by simp at before; omega)

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.TrieRup.checkShared_advances
