import ResidualCofactorBlocks

/-! Store bounded hidden components as separate disjunctions of restricted formulas. -/
namespace CanonicalResidual.PhaseJoin.Cofactor.Blocks

open Cslib.Logic.PL
open Trim (Query header visible)
open TernaryTable (Sample assignment samples)

def settled (b : Names) (s : Sample) (r : Clause Nat) : Bool :=
  r.any fun l => b.contains l.1 && (assignment s l.1 == l.2)

def phase (p : Query) (s : Sample) : CNF Nat := (p.1.filter fun r => !settled p.2 s r).map (visible p.2)

def merge (b : Names) (s : Sample) (a : Assignment) : Assignment :=
  fun v => if v ∈ b then assignment s v else a v

private theorem settled_iff {b : Names} {s : Sample} {r : Clause Nat} : settled b s r = true ↔
    ∃ l ∈ r, l.1 ∈ b ∧ assignment s l.1 = l.2 := by simp [settled,List.any_eq_true]

theorem phase_exact (p : Query) (s : Sample) (a : Assignment) :
    (phase p s).eval a = true ↔ p.1.eval (merge p.2 s a) = true := by
  simp only [phase,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter]
  constructor
  · intro valid r included
    apply (Clause.eval_eq_true_iff ..).mpr
    cases h : settled p.2 s r with
    | false =>
      obtain ⟨l,hl,holds⟩ := (Clause.eval_eq_true_iff ..).mp (valid r ⟨included,by simp [h]⟩)
      have under := List.mem_filter.mp hl
      have off : l.1 ∉ p.2 := by simpa using under.2
      exact ⟨l,under.1,by simpa [merge,off] using holds⟩
    | true =>
      obtain ⟨l,hl,inside,holds⟩ := settled_iff.mp h
      exact ⟨l,hl,by simpa [merge,inside] using holds⟩
  · intro valid r included
    obtain ⟨l,hl,holds⟩ := (Clause.eval_eq_true_iff ..).mp (valid r included.1)
    have off : l.1 ∉ p.2 := by
      intro inside
      have yes := settled_iff.mpr ⟨l,hl,inside,by simpa [merge,inside] using holds⟩
      simp [yes] at included
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,by simp [off]⟩,
      by simpa [merge,off] using holds⟩

def factor (k : Nat) (p : Query) : Factor := ([],(samples k p.2).map (phase p))

theorem factor_exact {k : Nat} {p : Query} (small : p.2.length ≤ k) (unique : p.2.Nodup) (a : Assignment) :
    evalFactor (factor k p) a = project p.1.eval p.2 a := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalFactor,factor,CNF.eval_nil,Bool.true_and,List.any_eq_true,List.mem_map,project_exact]
  constructor
  · rintro ⟨_,⟨s,_,rfl⟩,model⟩
    exact ⟨merge p.2 s a,fun v outside => by simp [merge,outside],(phase_exact p s a).mp model⟩
  · rintro ⟨w,agrees,model⟩
    obtain ⟨s,seen,inside⟩ := TernaryTable.samples_complete small unique w
    have eq : merge p.2 s a = w := by
      funext v
      by_cases localName : v ∈ p.2
      · simpa [merge,localName] using inside v localName
      · simpa [merge,localName] using (agrees v localName).symm
    exact ⟨phase p s,⟨s,seen,rfl⟩,(phase_exact p s a).mpr (by rwa [eq])⟩

def prepare (q : Query) : Query := (Trim.prune q,q.2)

def network (k : Nat) (q : Query) : Network :=
  (header q,[[]]) :: (blocks k q).map fun b => factor k (TwoTerminal.localRows q.1 b,b)

def compile (k : Nat) (q : Query) : Option Network :=
  let reduced := prepare q
  if ready k reduced then some (network k reduced) else none

theorem network_exact {k : Nat} {q : Query} (ok : ready k q = true) (a : Assignment) :
    eval (network k q) a = project q.1.eval q.2 a := by
  rw [← plan_project k q a,project_components (plan_private ok)]
  apply Bool.eq_iff_iff.mpr
  simp only [network,eval,List.all_eq_true,List.forall_mem_cons,List.forall_mem_map,
    plan,evalFactor,CNF.eval_nil,List.any_cons,List.any_nil,Bool.true_or,Bool.and_true,project]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro b
  apply forall_congr'
  intro seen
  have eq := factor_exact (p := (TwoTerminal.localRows q.1 b,b)) (ready_block ok seen).1 (block_unique seen) a
  change evalFactor (factor k (TwoTerminal.localRows q.1 b,b)) a = true ↔
    project (TwoTerminal.localRows q.1 b).eval b a = true
  rw [eq]

theorem compile_exact {k : Nat} {q : Query} {out : Network} (built : compile k q = some out) (a : Assignment) :
    eval out a = project q.1.eval q.2 a := by
  unfold compile at built
  dsimp only at built
  split at built
  · rename_i ok
    have eq := Option.some.inj built
    rw [← eq,network_exact ok]
    exact Trim.prune_project q a
  · contradiction

private theorem phase_names {p : Query} {s : Sample} {v : Nat} (hv : v ∈ (phase p s).vars) :
    v ∈ p.1.vars ∧ v ∉ p.2 := by
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨g,seen,rfl⟩ := List.mem_map.mp hr
  have inside := List.mem_filter.mp hl
  exact ⟨CNF.mem_vars.mpr ⟨g,(List.mem_filter.mp seen).1,bit,inside.1⟩,by simpa using inside.2⟩

theorem network_scope {k : Nat} {q : Query} (ok : ready k q = true) {v : Nat} (used : v ∈ Bucket.names (network k q)) :
    v ∈ q.1.vars ∧ v ∉ q.2 := by
  obtain ⟨g,present,live⟩ := Bucket.mem_names.mp used
  rcases List.mem_cons.mp present with rfl | localFactor
  · have inHeader : v ∈ (header q).vars := by simpa [Bucket.factorNames,CNF.vars] using live
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp inHeader
    have row := TwoTerminal.mem_outside.mp hr
    exact ⟨CNF.mem_vars.mpr ⟨r,row.1,bit,hl⟩,row.2 (v,bit) hl⟩
  · obtain ⟨b,inBlocks,rfl⟩ := List.mem_map.mp localFactor
    have inPhases : v ∈ ((samples k b).map (phase (TwoTerminal.localRows q.1 b,b))).flatMap CNF.vars := by
      simpa [Bucket.factorNames,factor,CNF.vars] using live
    obtain ⟨f,which,name⟩ := List.mem_flatMap.mp inPhases
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp which
    obtain ⟨before,outside⟩ := phase_names name
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp before
    exact ⟨CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,bit,hl⟩,
      fun hidden => outside ((ready_block ok inBlocks).2 r hr (v,bit) hl hidden)⟩

theorem compile_scope {k : Nat} {q : Query} {out : Network} (built : compile k q = some out)
    {v : Nat} (used : v ∈ Bucket.names out) : v ∈ q.1.vars ∧ v ∉ q.2 := by
  unfold compile at built
  dsimp only at built
  split at built
  · rename_i ok
    have ⟨before,off⟩ := network_scope ok ((Option.some.inj built).symm ▸ used)
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp before
    exact ⟨CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,hl⟩,off⟩
  · contradiction

end CanonicalResidual.PhaseJoin.Cofactor.Blocks

#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.compile_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.Blocks.compile_scope
