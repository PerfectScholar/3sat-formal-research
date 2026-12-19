import ResidualThreeGuardMatchingProjection
import ResidualGuardedLayerBankBranchPortVetoStarNative

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut
open GuardedCoreProjection (Projects)
open Distributed (Network)
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

set_option maxHeartbeats 750000

abbrev Query := CNF Nat × List Nat

def exposed (ns : List Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => ns.contains l.1)
def interior (ns : List Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => !(ns.contains l.1))

def packet (ns : List Nat) (r : Clause Nat) : Packet :=
  ((exposed ns r).getD 0 (0,false),interior ns r)

def rowOK (ns : List Nat) (r : Clause Nat) : Bool :=
  let tail := interior ns r
  (exposed ns r).length == 1 && tail.length == 2 &&
    !((tail.getD 0 (0,false)).1 == (tail.getD 1 (0,false)).1)

def packets (q : Query) : List Packet := q.1.map (packet q.2)

def pairOK (p q : Packet) : Bool :=
  !(p.1 == q.1) || p.2 == q.2 || !(p.2.any fun l => CommonPivot.touches l.1 q.2)

def bounded (ps : List Packet) : Bool := decide ((guards ps).length ≤ 3)
def matched (ps : List Packet) : Bool := ps.all (fun p => ps.all (pairOK p))
def rowsOK (q : Query) : Bool := q.1.all (rowOK q.2)

def projectReady (p : Bool × List Packet) : Option (CNF Nat) :=
  if p.1 && bounded p.2 && matched p.2 then some (summary p.2) else none

def project (q : Query) : Option (CNF Nat) := projectReady (rowsOK q,packets q)

private theorem private_away (ns : List Nat) (r : Clause Nat) {l : Literal Nat} (used : l ∈ (packet ns r).2) :
    l.1 ∉ ns := by
  have flag : !(ns.contains l.1) = true := (List.mem_filter.mp used).2
  exact fun second => by
    rw [List.contains_iff_mem.mpr second] at flag
    cases flag

private theorem row_view {ns : List Nat} {r : Clause Nat} (read : rowOK ns r = true) :
    (packet ns r).1.1 ∈ ns ∧
    ((packet ns r).2.length = 2 ∧ (support (packet ns r).2).card = 2) ∧
    ∀ a,(Clause.eval a r) = Clause.eval a ((packet ns r).1 :: (packet ns r).2) := by
  simp only [rowOK,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at read
  obtain ⟨⟨single,pair⟩,different⟩ := read
  obtain ⟨l,hasGuard⟩ := List.length_eq_one_iff.mp single
  have guard : (packet ns r).1 = l := by simp [packet,hasGuard]
  have lPresent : l ∈ exposed ns r := by simp [hasGuard]
  have onBoundary : l.1 ∈ ns := List.contains_iff_mem.mp (List.mem_filter.mp lPresent).2
  obtain ⟨x,y,hasBody⟩ : ∃ x y : Literal Nat, interior ns r = [x,y] := by
    generalize e : interior ns r = tail at pair ⊢
    rcases tail with _ | ⟨x,_ | ⟨y,_ | ⟨z,more⟩⟩⟩ <;> simp at pair
    exact ⟨x,y,rfl⟩
  have apart : x.1 ≠ y.1 := by simpa [hasBody] using different
  refine ⟨guard.symm ▸ onBoundary,⟨pair,?_⟩,?_⟩
  · change (support (interior ns r)).card = 2
    rw [hasBody,show support [x,y] = {x.1,y.1} by simp [support],Finset.card_pair apart]
  · intro a
    have same (t : Literal Nat) : t ∈ r ↔ t ∈ (packet ns r).1 :: (packet ns r).2 := by
      rw [guard,List.mem_cons]
      change t ∈ r ↔ t = l ∨ t ∈ interior ns r
      constructor
      · intro used
        cases inScope : ns.contains t.1 with
        | false => exact Or.inr (List.mem_filter.mpr ⟨used,by rw [inScope]; rfl⟩)
        | true =>
          have seen : t ∈ exposed ns r := List.mem_filter.mpr ⟨used,inScope⟩
          exact Or.inl (by simpa only [hasGuard,List.mem_singleton] using seen)
      · rintro (rfl | inside)
        · exact (List.mem_filter.mp lPresent).1
        · exact (List.mem_filter.mp inside).1
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff,same]

private theorem pairOK_sound {p q : Packet} (read : pairOK p q = true) (anchor : p.1 = q.1) (different : p.2 ≠ q.2) :
    Disjoint (support p.2) (support q.2) := by
  have off : (p.2 == q.2) = false := beq_eq_false_iff_ne.mpr different
  have disjointTest : (p.2.any (fun l => CommonPivot.touches l.1 q.2)) = false := by
    simpa only [pairOK,anchor,beq_self_eq_true,Bool.not_true,Bool.false_or,off,Bool.not_eq_true'] using read
  apply Finset.disjoint_left.mpr
  intro v used clash
  obtain ⟨l,inL,same⟩ := support_mem.mp used
  have hit : CommonPivot.touches l.1 q.2 = true :=
    (CommonPivot.touches_iff ..).mpr (support_mem.mp (same.symm ▸ clash))
  have found : (p.2.any (fun l => CommonPivot.touches l.1 q.2)) = true := List.any_eq_true.mpr ⟨l,inL,hit⟩
  exact Bool.false_ne_true (disjointTest.symm.trans found)

theorem project_exact {q : Query} {g : CNF Nat} (hit : project q = some g) (a : Nat → Bool) :
    g.eval a = true ↔ Projects q.1 q.2 a := by
  unfold project projectReady at hit
  split at hit
  · rename_i yes
    simp only [Bool.and_eq_true,rowsOK,List.all_eq_true,bounded,decide_eq_true_eq,matched] at yes
    obtain ⟨⟨row,cap⟩,checkedPairs⟩ := yes
    have shape : PairScope (packets q) := by
      constructor
      · intro p used
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
        exact (row_view (row r hr)).2.1
      · intro p hp other ho same different
        exact pairOK_sound (checkedPairs p hp other ho) same different
    have heads (p : Packet) (hp : p ∈ packets q) : p.1.1 ∈ q.2 := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      exact (row_view (row r hr)).1
    have outside (p : Packet) (hp : p ∈ packets q) (l : Literal Nat) (hl : l ∈ p.2) : l.1 ∉ q.2 := by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      exact private_away q.2 r hl
    have all (b : Nat → Bool) : (render (packets q)).eval b = true ↔ q.1.eval b = true := by
      simp only [render,packets,List.map_map]
      constructor
      · intro model
        exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => ((row_view (row r hr)).2.2 b).trans
          ((CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hr)))
      · intro model
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r used
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
        exact ((row_view (row s hs)).2.2 b).symm.trans ((CNF.eval_eq_true_iff ..).mp model s hs)
    obtain rfl := Option.some.inj hit
    exact (summary_exact shape cap heads outside a).trans
      (exists_congr (fun b => and_congr (all b) Iff.rfl))
  · cases hit

def reports (p : Network) : List (Option (CNF Nat)) :=
  p.2.map (fun f => project (f,Distributed.boundary p f))

def assemble (p : CNF Nat × List (Option (CNF Nat))) : Option (CNF Nat) :=
  if p.2.all Option.isSome then some (p.1 ++ p.2.flatMap (·.getD [])) else none

def compile (p : Network) : Option (CNF Nat) := assemble (p.1,reports p)

private theorem all_reports {p : Network} (all : (reports p).all Option.isSome = true) (a : Nat → Bool) :
    CNF.eval a ((reports p).flatMap (·.getD [])) = true ↔
      ∀ f ∈ p.2, Projects f (Distributed.boundary p f) a := by
  rw [CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro every f hf
    have found : project (f,Distributed.boundary p f) ∈ reports p := List.mem_map_of_mem hf
    have someReport := List.all_eq_true.mp all _ found
    cases h : project (f,Distributed.boundary p f) with
    | none => simp [h] at someReport
    | some g => exact (project_exact h a).mp (by simpa only [h,Option.getD_some] using every _ found)
  · intro every o used
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp used
    have someReport := List.all_eq_true.mp all _ used
    cases h : project (f,Distributed.boundary p f) with
    | none => simp [h] at someReport
    | some g => simpa only [h,Option.getD_some] using (project_exact h a).mpr (every f hf)

theorem compile_exact {p : Network} {g : CNF Nat} (hit : compile p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b, (Distributed.formula p).eval b = true ∧ ∀ v,Distributed.Public p v → b v = a v := by
  unfold compile assemble at hit
  split at hit
  · rename_i all
    obtain rfl := Option.some.inj hit
    rw [CNF.eval_append,Bool.and_eq_true,all_reports all]
    exact Distributed.glue a
  · cases hit

theorem compile_sat {p : Network} {g : CNF Nat} (hit : compile p = some g) :
    g.Satisfiable ↔ (Distributed.formula p).Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,sat,_⟩ := (compile_exact hit a).mp yes
    exact ⟨b,sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(compile_exact hit a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

def solve (p : Network) : Option Bool := (compile p).bind Star.solve

theorem solve_exact {p : Network} {answer : Bool} (hit : solve p = some answer) :
    answer = true ↔ (Distributed.formula p).Satisfiable := by
  unfold solve at hit
  cases h : compile p with
  | none => simp [h] at hit
  | some g =>
    rw [h] at hit
    exact (Star.solve_exact hit).trans (compile_sat h)

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings
