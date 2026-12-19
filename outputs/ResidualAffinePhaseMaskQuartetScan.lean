import ResidualAffinePhaseMaskQuartet

/-! Share eligibility and internal pair tests before looking for a four-clause cover. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Apart Satisfiable)
open AffineRelativeBasis (holds_append)
open DenialRank (RankAtLeast Entails)

abbrev Pair := Row × Row
abbrev Groups := Pair × Pair

def cross {α : Type} (xs : List α) : List (α × α) := xs.flatMap fun a => xs.map fun b => (a,b)

theorem cross_mem {α : Type} {xs : List α} {a b : α} : (a,b) ∈ cross xs ↔ a ∈ xs ∧ b ∈ xs := by
  constructor
  · intro seen
    obtain ⟨u,hu,withU⟩ := List.mem_flatMap.mp seen
    obtain ⟨v,hv,same⟩ := List.mem_map.mp withU
    cases same
    exact ⟨hu,hv⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hb⟩

def pending (q : Query) : CNF Nat := q.2.filter (fun c => eligible (q.1,c))

def apartPair (p : Equations × Pair) : Bool := !AffineClauseVolume.compatibleDenials p

def paired (q : Query) : List Pair := (cross (pending q)).filter (fun p => apartPair (q.1,p))

theorem paired_mem {q : Query} {c d : Row} : (c,d) ∈ paired q ↔
    (c ∈ q.2 ∧ eligible (q.1,c) = true) ∧ (d ∈ q.2 ∧ eligible (q.1,d) = true) ∧ Apart q.1 c d := by
  rw [paired,List.mem_filter,cross_mem,pending,List.mem_filter,List.mem_filter,apartPair,AffineClauseVolume.compatible_false]
  tauto

def block (g : Groups) : CNF Nat := [g.1.1,g.1.2,g.2.1,g.2.2]

def groups (q : Query) : List (CNF Nat) := (cross (paired q)).map block

theorem groups_ready {q : Query} {f : CNF Nat} (used : f ∈ groups q) :
    ∀ c ∈ f, c ∈ q.2 ∧ eligible (q.1,c) = true := by
  obtain ⟨⟨⟨a,b⟩,⟨d,e⟩⟩,found,rfl⟩ := List.mem_map.mp used
  obtain ⟨left,right⟩ := cross_mem.mp found
  obtain ⟨aSeen,bSeen,_⟩ := paired_mem.mp left
  obtain ⟨dSeen,eSeen,_⟩ := paired_mem.mp right
  intro c hc
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact aSeen
  · exact bSeen
  · exact dSeen
  · exact eSeen

def learned (q : Query) : Equations := (groups q).filterMap (fun f => inspectReady (q.1,f))

theorem learned_sound (q : Query) (a : Assignment) (model : AffineUnitPropagation.Holds q a) : (learned q).Holds a := by
  intro e he
  obtain ⟨f,used,hit⟩ := List.mem_filterMap.mp he
  have ready := groups_ready used
  apply (inspectReady_exact (q := (q.1,f)) (fun c hc => (ready c hc).2) hit a model.1).mpr
  exact (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp model.2 c (ready c hc).1

theorem learned_complete {q : Query} {c₁ c₂ c₃ c₄ : Row} {e : Eqn}
    (ready : ∀ c ∈ [c₁,c₂,c₃,c₄], c ∈ q.2 ∧ eligible (q.1,c) = true)
    (inside : XORSAT.Satisfiable (e::q.1)) (outside : XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1))
    (law : Entails q.1 [c₁,c₂,c₃,c₄] e) :
    ∃ g ∈ learned q, ∀ a : Assignment, q.1.Holds a → (g.Holds a ↔ e.Holds a) := by
  let f : CNF Nat := [c₁,c₂,c₃,c₄]
  have every : ∀ c ∈ f, eligible (q.1,c) = true := fun c hc => (ready c hc).2
  have ranks : ∀ c ∈ f, RankAtLeast q.1 c (2+1) :=
    fun c hc _ => ((eligible_exact ..).mp (every c hc)).2.2.ge
  have ⟨exactly,apart⟩ := DenialRank.tight_cover (f := f) 2 inside outside ranks law rfl
  have apartFirst : Apart q.1 c₁ c₂ := (List.pairwise_cons.mp apart).1 _ (by simp)
  have apartSecond : Apart q.1 c₃ c₄ :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp apart).2).2).1 _ (by simp)
  have left : (c₁,c₂) ∈ paired q := paired_mem.mpr ⟨ready _ (by simp),ready _ (by simp),apartFirst⟩
  have right : (c₃,c₄) ∈ paired q := paired_mem.mpr ⟨ready _ (by simp),ready _ (by simp),apartSecond⟩
  have group : f ∈ groups q := List.mem_map.mpr ⟨_,cross_mem.mpr ⟨left,right⟩,rfl⟩
  have yes := inspectReady_complete (q := (q.1,f)) (e := e) rfl every inside outside law
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨g,List.mem_filterMap.mpr ⟨f,group,hit⟩,fun a base =>
    (inspectReady_exact every hit a base).trans (exactly a base).symm⟩

def strengthen (q : Query) : Query := (learned q ++ q.1,q.2)

theorem strengthen_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (strengthen q) a ↔ AffineUnitPropagation.Holds q a := by
  change ((learned q ++ q.1).Holds a ∧ q.2.eval a = true) ↔ AffineUnitPropagation.Holds q a
  rw [holds_append]
  exact ⟨fun ⟨⟨_,base⟩,rest⟩ => ⟨base,rest⟩,fun model => ⟨⟨learned_sound q a model,model.1⟩,model.2⟩⟩

def prepare (q : Query) : Query := strengthen (Feedback.close q)

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (strengthen_exact _ a).trans (Feedback.close_exact q a)

def solve (q : Query) : Option Bool :=
  (Feedback.solve (prepare q)).orElse (fun _ => Feedback.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases found : Feedback.solve (prepare q) with
  | none => exact Feedback.solve_exact (by simpa [solve,found] using hit)
  | some answer =>
    have same : answer = b := by simpa [solve,found] using hit
    subst b
    exact (Feedback.solve_exact found).trans (exists_congr (prepare_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : Feedback.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases attempt : Feedback.solve (prepare q) <;> simp [attempt,prior] at found
  | some a =>
    have same : a = true ↔ b = true := (solve_exact found).trans (Feedback.solve_exact prior).symm
    cases a <;> cases b <;> simp_all

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i checked
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp checked)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet
