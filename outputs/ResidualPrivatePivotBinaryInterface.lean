import ResidualCheckedBinaryInterface
import ResidualSinglePairPivotNative
import GuardedCoreProjection

namespace CanonicalResidual.PinSummary.ExteriorScope.PrivatePivotBinaryInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open GuardedCoreProjection (Projects)
open GuardComponents (Block Query accepts splitRows splitComponents components_cover
  components_separate glue_exteriors)
open TwoNameComponentQuotient (Names)

set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

def eligible (s : Names) (f : CNF Nat) (v : Nat) : Bool :=
  !s.contains v && SinglePairPivot.eligible (f,v)

def pick (s : Names) (f : CNF Nat) : Option Nat := f.vars.find? (eligible s f)

def reduce (s : Names) (f : CNF Nat) : CNF Nat :=
  (pick s f).elim f (fun v => BoundedPivot.output (f,v))

theorem picked {s : Names} {f : CNF Nat} {v : Nat} (hit : pick s f = some v) :
    v ∉ s ∧ SinglePairPivot.eligible (f,v) = true ∧ v ∈ f.vars := by
  have test := List.find?_some (p := eligible s f) hit
  simp only [eligible,Bool.and_eq_true,Bool.not_eq_true'] at test
  refine ⟨?_,test.2,List.mem_of_find?_eq_some hit⟩
  intro present
  rw [List.contains_iff_mem.mpr present] at test
  cases test.1

theorem reduce_projects (s : Names) (f : CNF Nat) (x : Nat → Bool) :
    Projects (reduce s f) s x ↔ Projects f s x := by
  cases h : pick s f with
  | none => simp [reduce,h]
  | some v =>
    have off := (picked h).1
    change (∃ a, (reduce s f).eval a = true ∧ GuardedCoreProjection.Agree s a x) ↔ _
    simp only [reduce,h,Option.elim_some,BoundedPivot.output_exact]
    constructor
    · rintro ⟨a,⟨bit,model⟩,same⟩
      refine ⟨Function.update a v bit,model,fun w hw => ?_⟩
      have apart : w ≠ v := by
        intro eq
        subst w
        exact off hw
      rw [Function.update_of_ne apart]
      exact same w hw
    · rintro ⟨a,model,same⟩
      exact ⟨a,⟨a v,by rwa [Function.update_eq_self]⟩,same⟩

theorem reduce_encoding (s : Names) (f : CNF Nat) :
    (encCNF (reduce s f)).length ≤ (encCNF f).length := by
  cases h : pick s f with
  | none => simp [reduce,h]
  | some v => simpa [reduce,h] using SinglePairPivot.output_encoding (f,v) (picked h).2.1

private theorem iterate_fixed {s : Names} (n : Nat) (f : CNF Nat) (enough : f.length ≤ n) :
    pick s ((reduce s)^[n] f) = none := by
  induction n generalizing f with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    rfl
  | succ n ih =>
    cases h : pick s f with
    | none =>
      have fixed : reduce s f = f := by simp [reduce,h]
      exact (congrArg (pick s) (Function.iterate_fixed fixed (n+1))).trans h
    | some v =>
      rw [Function.iterate_succ_apply]
      apply ih
      have smaller := SinglePairPivot.output_decreases (f,v) (picked h).2.1 (picked h).2.2
      simp only [reduce,h,Option.elim_some]
      change (BoundedPivot.output (f,v)).length < f.length at smaller
      omega

def saturate (q : Query) : CNF Nat := (reduce q.2)^[q.1.length] q.1

theorem saturate_fixed (q : Query) : pick q.2 (saturate q) = none :=
  iterate_fixed q.1.length q.1 le_rfl

theorem saturate_projects (q : Query) (x : Nat → Bool) :
    Projects (saturate q) q.2 x ↔ Projects q.1 q.2 x := by
  unfold saturate
  generalize q.1.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',reduce_projects,ih]

def raw (b : Block) : CNF Nat := b.map fun r => r.1 ++ r.2

def binary (b : Block) : Bool := (raw b).all (fun r => decide (r.length ≤ 2))

def charge (b : Block) : Nat := if binary b then 0 else CheckedBinaryInterface.cost b

def billed (bs : List Block) : Nat := (bs.map charge).sum

def report (cap : Nat) (b : Block) : Option (CNF Nat) :=
  if binary b then some (raw b) else CheckedBinaryInterface.checked cap b

def blocks (q : Query) : List Block := splitComponents (splitRows q)

theorem origin {q : Query} {b : Block} {r : GuardComponents.Row}
    (hb : b ∈ blocks q) (used : r ∈ b) :
    ∃ c ∈ q.1, r = (inner q.2 c,outer q.2 c) := by
  have named := (components_cover (splitRows q)).mem_iff.mp
    (List.mem_flatten.mpr ⟨b,hb,used⟩)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp named
  exact ⟨c,hc,rfl⟩

theorem inside_kept {q : Query} {b : Block} (hb : b ∈ blocks q) :
    BinaryComponentInterface.inside b ⊆ q.2 := by
  intro v used
  obtain ⟨r,hr,member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp member
  obtain ⟨c,_,rfl⟩ := origin hb hr
  exact List.contains_iff_mem.mp (List.mem_filter.mp hl).2

theorem raw_eval {q : Query} {b : Block} (hb : b ∈ blocks q) (x a : Nat → Bool) :
    (raw b).eval (blend q.2 x a) = true ↔ accepts b x a := by
  have same (r : GuardComponents.Row) (hr : r ∈ b) :
      Clause.eval (blend q.2 x a) (r.1 ++ r.2) = (r.1.eval x || r.2.eval a) := by
    obtain ⟨c,_,rfl⟩ := origin hb hr
    rw [show ∀ (u v : Clause Nat), (u ++ v).eval (blend q.2 x a) =
      (u.eval (blend q.2 x a) || v.eval (blend q.2 x a)) by
        intro u v
        simp only [Clause.eval,List.any_append]]
    congr 1 <;> apply Clause.eval_congr <;> intro l hl
    · have yes := List.contains_iff_mem.mp (List.mem_filter.mp hl).2
      simp [blend,yes]
    · have no : l.1 ∉ q.2 := by simpa [List.contains_iff_mem] using (List.mem_filter.mp hl).2
      simp [blend,no]
  constructor
  · intro eval r used
    have yes := (CNF.eval_eq_true_iff ..).mp eval _ (List.mem_map_of_mem used)
    rw [same r used,Bool.or_eq_true] at yes
    exact yes
  · intro eval
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    rw [same r hr,Bool.or_eq_true]
    exact eval r hr

theorem report_exact {cap : Nat} {q : Query} {b : Block} {g : CNF Nat}
    (hb : b ∈ blocks q) (hit : report cap b = some g) :
    (∀ r ∈ g,r.length ≤ 2) ∧
      (∀ x : Nat → Bool, g.eval x = true → ∃ a,accepts b x a) ∧
      (∀ x a : Nat → Bool, accepts b x a → g.eval (blend q.2 x a) = true) := by
  unfold report at hit
  split at hit
  · rename_i small
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp small r hr),?_,?_⟩
    · intro x model
      have same : blend q.2 x x = x := by funext v; simp [blend]
      exact ⟨x,(raw_eval hb x x).mp (same.symm ▸ model)⟩
    · exact fun x a => (raw_eval hb x a).mpr
  · obtain ⟨_,small,exact_⟩ := CheckedBinaryInterface.checked_spec hit
    refine ⟨small,fun x => (exact_ x).mp,?_⟩
    intro x a model
    apply (exact_ _).mpr
    refine ⟨a,(BinaryComponentInterface.accepts_inside_congr ?_).mpr model⟩
    intro v hv
    simp [blend,inside_kept hb hv]

theorem raw_blocks_eval (q : Query) (x a : Nat → Bool) :
    q.1.eval (blend q.2 x a) = true ↔ ∀ b ∈ blocks q,accepts b x a := by
  constructor
  · intro model b hb r hr
    obtain ⟨c,hc,rfl⟩ := origin hb hr
    have one := (CNF.eval_eq_true_iff ..).mp model c hc
    rwa [eval_blend,Bool.or_eq_true] at one
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    have split : (inner q.2 c,outer q.2 c) ∈ splitRows q := List.mem_map_of_mem hc
    obtain ⟨b,hb,hr⟩ := List.mem_flatten.mp ((components_cover (splitRows q)).mem_iff.mpr split)
    rw [eval_blend,Bool.or_eq_true]
    exact model b hb _ hr

def compile (cap : Nat) (q : Query) : Option (CNF Nat) :=
  let bs := blocks q
  if billed bs ≤ cap then CheckedBinaryInterface.combine (bs.map (report cap)) else none

theorem compile_exact {cap : Nat} {q : Query} {g : CNF Nat} (hit : compile cap q = some g) :
    billed (blocks q) ≤ cap ∧ (∀ r ∈ g,r.length ≤ 2) ∧ (g.Satisfiable ↔ q.1.Satisfiable) := by
  dsimp only [compile] at hit
  split at hit
  · rename_i enough
    unfold CheckedBinaryInterface.combine at hit
    split at hit
    · rename_i all
      obtain rfl := (Option.some.inj hit).symm
      have localReport (b : Block) (hb : b ∈ blocks q) : ∃ f,report cap b = some f := by
        have ready := List.all_eq_true.mp all (report cap b) (List.mem_map_of_mem hb)
        cases h : report cap b with
        | none => simp [h] at ready
        | some f => exact ⟨f,rfl⟩
      refine ⟨enough,?_,?_⟩
      · intro r used
        obtain ⟨b,hb,inReport⟩ := List.mem_flatMap.mp
          (by simpa only [List.flatMap_map] using List.mem_dedup.mp used)
        obtain ⟨f,hf⟩ := localReport b hb
        exact (report_exact hb hf).1 r (by simpa only [hf,Option.getD_some] using inReport)
      · constructor
        · rintro ⟨x,model⟩
          have localModel (b : Block) (hb : b ∈ blocks q) : ∃ a,accepts b x a := by
            obtain ⟨f,hf⟩ := localReport b hb
            apply (report_exact hb hf).2.1 x
            apply (CNF.eval_eq_true_iff ..).mpr
            intro r hr
            apply (CNF.eval_eq_true_iff ..).mp model r
            apply List.mem_dedup.mpr
            rw [List.flatMap_map]
            exact List.mem_flatMap.mpr ⟨b,hb,by simpa only [hf,Option.getD_some] using hr⟩
          obtain ⟨a,joined⟩ := (glue_exteriors (blocks q) x (components_separate _)).mpr localModel
          exact ⟨blend q.2 x a,(raw_blocks_eval q x a).mpr joined⟩
        · rintro ⟨x,model⟩
          have same : blend q.2 x x = x := by funext v; simp [blend]
          have allModels := (raw_blocks_eval q x x).mp (same.symm ▸ model)
          refine ⟨x,(CNF.eval_eq_true_iff ..).mpr ?_⟩
          intro r used
          obtain ⟨b,hb,inReport⟩ := List.mem_flatMap.mp
            (by simpa only [List.flatMap_map] using List.mem_dedup.mp used)
          obtain ⟨f,hf⟩ := localReport b hb
          have good := (report_exact hb hf).2.2 x x (allModels b hb)
          rw [same] at good
          exact (CNF.eval_eq_true_iff ..).mp good r (by simpa only [hf,Option.getD_some] using inReport)
    · contradiction
  · contradiction

theorem saturate_sat (q : Query) : (saturate q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨x,model⟩
    obtain ⟨a,ha,_⟩ := (saturate_projects q x).mp ⟨x,model,fun _ _ => rfl⟩
    exact ⟨a,ha⟩
  · rintro ⟨x,model⟩
    obtain ⟨a,ha,_⟩ := (saturate_projects q x).mpr ⟨x,model,fun _ _ => rfl⟩
    exact ⟨a,ha⟩

def prepare (cap : Nat) (q : Query) : Option (CNF Nat) := compile cap (saturate q,q.2)

def locate (cap : Nat) (f : CNF Nat) : Option (CNF Nat) :=
  (BinaryComponentInterface.candidates f).findSome? fun s => prepare cap (f,s)

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  ((locate cap f).map fun g => TwoSAT.solve g).orElse
    (fun _ => CheckedBinaryInterface.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem prepare_exact {cap : Nat} {q : Query} {g : CNF Nat} (hit : prepare cap q = some g) :
    (∀ r ∈ g,r.length ≤ 2) ∧ (g.Satisfiable ↔ q.1.Satisfiable) := by
  obtain ⟨_,width,exact_⟩ := compile_exact hit
  exact ⟨width,exact_.trans (saturate_sat q)⟩

private theorem decide_prepared {cap : Nat} {q : Query} {g : CNF Nat}
    (hit : prepare cap q = some g) : TwoSAT.solve g = true ↔ q.1.Satisfiable := by
  obtain ⟨width,exact_⟩ := prepare_exact hit
  exact ((TwoSAT.solve_eq_true_iff_mem g).trans (and_iff_right width)).trans exact_

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {answer : Bool}
    (hit : solveWith cap f = some answer) : answer = true ↔ f.Satisfiable := by
  cases h : locate cap f with
  | none => exact CheckedBinaryInterface.solve_with_exact (by simpa [solveWith,h] using hit)
  | some g =>
    obtain ⟨_,s,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : TwoSAT.solve g = answer := by simpa [solveWith,h] using hit
    exact eq ▸ decide_prepared ran

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names} {g : CNF Nat}
    (candidate : s ∈ BinaryComponentInterface.candidates f) (found : prepare cap (f,s) = some g) :
    solveWith cap f = some (TwoSAT.solve g) := by
  cases h : locate cap f with
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) s candidate
    rw [found] at bad
    contradiction
  | some h' =>
    obtain ⟨_,t,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((decide_prepared ran).trans (decide_prepared found).symm)
    simp [solveWith,h,same]

theorem extends_checked {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : CheckedBinaryInterface.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate cap f with
  | none => simpa [solveWith,h] using hit
  | some g =>
    obtain ⟨_,s,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((decide_prepared ran).trans (CheckedBinaryInterface.solve_with_exact hit).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.PrivatePivotBinaryInterface
