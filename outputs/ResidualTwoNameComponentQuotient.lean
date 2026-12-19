import ResidualScopeGuardComponentNative
import ResidualScopeExteriorBranchNative
import ResidualSemanticSupportPrivateWitnessFusionPeak

namespace CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open GuardComponents (Block Query accepts outsideNames splitRows splitComponents)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak
  (least least_spec least_total)

set_option maxHeartbeats 3100000
set_option maxRecDepth 20000

abbrev Names := List Nat
abbrev SplitRow := GuardComponents.Row
abbrev Plan := Names × List Block

def exterior (b : Block) : Names := (outsideNames b).dedup
def renameLiteral (s : Names) (l : Literal Nat) : Literal Nat := (s.idxOf l.1,l.2)
def renameRow (s : Names) (r : SplitRow) : SplitRow := (r.1,r.2.map (renameLiteral s))
def normalize (b : Block) : Block := b.map (renameRow (exterior b))

private theorem exterior_used {b : Block} {r : SplitRow} {l : Literal Nat} (seen : r ∈ b) (used : l ∈ r.2) :
    l.1 ∈ exterior b :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨r,seen,List.mem_map_of_mem used⟩)

private theorem eval_rename (s : Names) (c : Clause Nat) (a : Nat → Bool) :
    Clause.eval a (c.map (renameLiteral s)) = c.eval (a ∘ s.idxOf) := by
  simp only [Clause.eval,List.any_map]
  apply List.any_congr rfl
  intro l
  cases l
  rfl

theorem normalize_exact (b : Block) (x : Nat → Bool) :
    (∃ a, accepts (normalize b) x a) ↔ ∃ a, accepts b x a := by
  constructor
  · rintro ⟨a,yes⟩
    refine ⟨a ∘ (exterior b).idxOf,fun r hr => ?_⟩
    have local_ := yes (renameRow (exterior b) r) (List.mem_map_of_mem hr)
    simpa only [renameRow,eval_rename] using local_
  · rintro ⟨a,yes⟩
    let model (i : Nat) := a (((exterior b)[i]?).getD 0)
    refine ⟨model,?_⟩
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have eq : r.2.eval (model ∘ (exterior b).idxOf) = r.2.eval a := by
      apply Clause.eval_congr
      intro l hl
      simp [model,List.getElem?_idxOf (exterior_used hr hl)]
    simpa only [renameRow,eval_rename,eq] using yes r hr

theorem normalize_exterior (b : Block) : (exterior (normalize b)).length ≤ (exterior b).length := by
  have sub : exterior (normalize b) ⊆ List.range (exterior b).length := by
    intro v hv
    obtain ⟨t,ht,inRow⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp inRow
    obtain ⟨src,seen,rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mpr (eq ▸ List.idxOf_lt_length_of_mem (exterior_used hr seen))
  have unique : (exterior (normalize b)).Nodup := List.nodup_dedup _
  exact (unique.length_le_of_subset sub).trans_eq List.length_range

def blocks (q : Query) : List Block := ((splitComponents (splitRows q)).map normalize).dedup
def work (bs : List Block) : Nat := (bs.map fun b => 2^(exterior b).length).sum

theorem blocks_exact (q : Query) (x : Nat → Bool) :
    (∀ b ∈ blocks q, ∃ a, accepts b x a) ↔ ∃ a, q.1.eval (blend q.2 x a) = true := by
  have all : (∀ b ∈ blocks q, ∃ a, accepts b x a) ↔
      ∀ b ∈ splitComponents (splitRows q), ∃ a, accepts b x a := by
    constructor
    · intro cover b used
      exact (normalize_exact b x).mp (cover _ (List.mem_dedup.mpr (List.mem_map_of_mem used)))
    · intro cover b used
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
      exact (normalize_exact c x).mpr (cover c hc)
  rw [all,← GuardComponents.glue_exteriors _ x (GuardComponents.components_separate _)]
  apply exists_congr
  intro a
  constructor
  · intro cover
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have row : (inner q.2 r,outer q.2 r) ∈ splitRows q := List.mem_map_of_mem used
    obtain ⟨b,hb,stored⟩ := List.mem_flatten.mp ((GuardComponents.components_cover _).mem_iff.mpr row)
    rw [eval_blend,Bool.or_eq_true]
    exact cover b hb _ stored
  · intro all b used r hr
    have source := (GuardComponents.components_cover _).mem_iff.mp (List.mem_flatten.mpr ⟨b,used,hr⟩)
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp source
    have yes := (CNF.eval_eq_true_iff ..).mp all c hc
    rwa [eval_blend,Bool.or_eq_true] at yes

def rowPass (pins model : Names) (r : SplitRow) : Bool :=
  r.1.eval pins.contains || r.2.eval model.contains

def localPass (cap : Nat) (pins : Names) (b : Block) : Bool :=
  (interior cap (exterior b)).any (fun model => b.all (rowPass pins model))

theorem local_pass_exact {cap : Nat} {b : Block} (enough : 2^(exterior b).length ≤ cap)
    (pins : Names) : localPass cap pins b = true ↔ ∃ a, accepts b pins.contains a := by
  constructor
  · intro hit
    obtain ⟨model,_,covered⟩ := List.any_eq_true.mp hit
    exact ⟨model.contains,fun r hr => Bool.or_eq_true_iff.mp (List.all_eq_true.mp covered r hr)⟩
  · rintro ⟨a,covered⟩
    let model := (exterior b).filter a
    apply List.any_eq_true.mpr
    refine ⟨model,interior_exact enough a,List.all_eq_true.mpr ?_⟩
    intro r hr
    have eq : r.2.eval model.contains = r.2.eval a := by
      apply Clause.eval_congr
      intro l hl
      have seen := exterior_used hr hl
      cases h : a l.1 <;> simp [model,List.mem_filter,seen,h]
    exact Bool.or_eq_true_iff.mpr (by simpa only [eq] using covered r hr)

def replay (cap : Nat) (p : Plan) : Bool :=
  (interior 4 p.1).any fun pins => p.2.all (localPass cap pins)

theorem local_work_le {b : Block} {bs : List Block} (used : b ∈ bs) :
    2^(exterior b).length ≤ work bs :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun b : Block => 2^(exterior b).length) used)

theorem replay_exact {q : Query} {cap : Nat} (pinsSmall : q.2.length ≤ 2) (enough : work (blocks q) ≤ cap) :
    replay cap (q.2,blocks q) = true ↔ q.1.Satisfiable := by
  have fits (b : Block) (used : b ∈ blocks q) : 2^(exterior b).length ≤ cap := by
    exact (local_work_le used).trans enough
  have four : 2^q.2.length ≤ 4 := Nat.pow_le_pow_right (by decide) pinsSmall
  constructor
  · intro success
    obtain ⟨pins,_,covered⟩ := List.any_eq_true.mp success
    obtain ⟨a,model⟩ := (blocks_exact q pins.contains).mp fun b used =>
      (local_pass_exact (fits b used) pins).mp (List.all_eq_true.mp covered b used)
    exact ⟨_,model⟩
  · rintro ⟨a,model⟩
    let pins := q.2.filter a
    have same : blend q.2 pins.contains a = a := by
      funext v
      by_cases inside : v ∈ q.2
      · cases h : a v <;> simp [blend,pins,List.mem_filter,inside,h]
      · simp [blend,inside]
    have complete : ∀ b ∈ blocks q, ∃ v, accepts b pins.contains v :=
      (blocks_exact q pins.contains).mpr ⟨a,by rwa [same]⟩
    exact List.any_eq_true.mpr ⟨pins,interior_exact four a,List.all_eq_true.mpr
      (fun b used => (local_pass_exact (fits b used) pins).mpr (complete b used))⟩

theorem inspected_assignments {cap : Nat} {p : Plan} (small : p.1.length ≤ 2)
    (enough : work p.2 ≤ cap) :
    (interior 4 p.1).length *
      (p.2.map (fun b => (interior cap (exterior b)).length)).sum ≤ 4*cap := by
  have outer : 2^p.1.length ≤ 4 := Nat.pow_le_pow_right (by decide) small
  have fits (b : Block) (used : b ∈ p.2) : 2^(exterior b).length ≤ cap :=
    (local_work_le used).trans enough
  have counts : p.2.map (fun b => (interior cap (exterior b)).length) =
      p.2.map (fun b => 2^(exterior b).length) := by
    apply List.map_congr_left
    intro b hb
    simp only [interior_count,interiorWidth,ite_eq_left (fits b hb)]
  rw [counts,interior_count,interiorWidth,ite_eq_left outer]
  exact Nat.mul_le_mul outer enough

def candidates (f : CNF Nat) : List Names :=
  let names := f.distinctVars
  [] :: names.map (fun v => [v]) ++ names.flatMap (fun v => names.map fun w => [v,w])

theorem candidate_count (f : CNF Nat) :
    (candidates f).length = 1+f.distinctVars.length+f.distinctVars.length^2 := by
  let names := f.distinctVars
  have count (xs : Names) : (xs.flatMap (fun v => names.map fun w => [v,w])).length =
      xs.length*names.length := by
    induction xs with
    | nil => simp
    | cons v tail ih => simp [ih,Nat.add_mul,Nat.add_comm]
  change ([] :: names.map (fun v => [v]) ++ names.flatMap (fun v => names.map fun w => [v,w])).length = _
  simp only [List.length_cons,List.length_append,List.length_map,count,pow_two]
  ac_rfl

def admit (cap : Nat) (q : Query) : Option Plan :=
  let bs := blocks q
  if q.2.length ≤ 2 ∧ work bs ≤ cap then some (q.2,bs) else none

def offers (cap : Nat) (f : CNF Nat) : List Plan :=
  (candidates f).flatMap (fun cut => (admit cap (f,cut)).toList)

def price (p : Plan) : Nat := work p.2

def locate (cap : Nat) (f : CNF Nat) : Option Plan := least price (offers cap f)

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool := (locate cap f).map (replay cap)

theorem admit_spec {cap : Nat} {q : Query} {p : Plan} (hit : admit cap q = some p) :
    p = (q.2,blocks q) ∧ q.2.length ≤ 2 ∧ work (blocks q) ≤ cap := by
  change (if q.2.length ≤ 2 ∧ work (blocks q) ≤ cap then some (q.2,blocks q) else none) = some p at hit
  split at hit
  · rename_i fit
    exact ⟨(Option.some.inj hit).symm,fit.1,fit.2⟩
  · contradiction

theorem locate_spec {cap : Nat} {f : CNF Nat} {p : Plan} (hit : locate cap f = some p) :
    ∃ cut ∈ candidates f, p = (cut,blocks (f,cut)) ∧ cut.length ≤ 2 ∧ work (blocks (f,cut)) ≤ cap := by
  obtain ⟨cut,used,chosen⟩ := List.mem_flatMap.mp (least_spec hit).1
  exact ⟨cut,used,admit_spec (Option.mem_toList.mp chosen)⟩

theorem locate_minimal {cap : Nat} {f : CNF Nat} {p : Plan} (hit : locate cap f = some p)
    {cut : Names} (used : cut ∈ candidates f) (small : cut.length ≤ 2) (fits : work (blocks (f,cut)) ≤ cap) :
    work p.2 ≤ work (blocks (f,cut)) := by
  have offered : (cut,blocks (f,cut)) ∈ offers cap f := List.mem_flatMap.mpr
    ⟨cut,used,by simp [admit,small,fits]⟩
  exact (least_spec hit).2 _ offered

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨p,chosen,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨cut,_,rfl,small,fit⟩ := locate_spec chosen
  exact eq ▸ replay_exact small fit

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names}
    (small : s.length ≤ 2) (source : s ⊆ f.distinctVars) (fits : work (blocks (f,s)) ≤ cap) :
    (solveWith cap f).isSome = true := by
  have found : s ∈ candidates f := by
    rcases s with _ | ⟨a,tail⟩
    · simp [candidates]
    · rcases tail with _ | ⟨b,tail⟩
      · exact List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map.mpr ⟨a,source List.mem_cons_self,rfl⟩))
      · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small; omega)
        subst tail
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨a,source List.mem_cons_self,List.mem_map_of_mem (source (by simp))⟩))
  have offered : (s,blocks (f,s)) ∈ offers cap f := List.mem_flatMap.mpr
    ⟨s,found,by simp [admit,small,fits]⟩
  unfold solveWith locate
  rw [Option.isSome_map]
  exact least_total (fun eq => List.not_mem_nil (eq ▸ offered))

def budget (f : CNF Nat) : Nat := (f.length+1)^6
def solve (f : CNF Nat) : Option Bool := solveWith (budget f) f

end CanonicalResidual.PinSummary.ExteriorScope.TwoNameComponentQuotient
