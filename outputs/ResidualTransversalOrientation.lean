import ResidualTransversalSquareNative
import ResidualTransversalComponentHallNative

/-! Recover one Boolean variable per conflict block, then combine repeated choices before search. -/
namespace CanonicalResidual.ConflictTransversal.Orientation

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL

def adjacent (es : Edges) (u v : Nat) : Bool := es.contains (u,v) || es.contains (v,u)

theorem adjacent_exact {es : Edges} {u v : Nat} : adjacent es u v = true ↔ Adjacent es u v := by
  simp [adjacent,Adjacent]

def used (g : Instance Nat) (v : Nat) : Bool := (ComponentHall.incident g.2).contains v

def close (es : Edges) (v : Nat) : List Nat := ComponentHall.grow es (ComponentHall.grow es [v])

def root (g : Instance Nat) (v : Nat) : Nat :=
  (g.1.flatten.filter (fun w => (close g.2 v).contains w)).headD v

def label (g : Instance Nat) (v : Nat) : Literal Nat := (root g v,!(adjacent g.2 v (root g v)))

def oppositeSides (g : Instance Nat) (u v : Nat) : Bool :=
  used g u && used g v && ((label g u).1 == (label g v).1) && ((label g u).2 != (label g v).2)

def checked (g : Instance Nat) : Bool :=
  g.1.flatten.all fun u => g.1.flatten.all fun v => adjacent g.2 u v == oppositeSides g u v

private theorem opposite_exact {g : Instance Nat} {u v : Nat} : oppositeSides g u v = true ↔
    used g u = true ∧ used g v = true ∧ (label g u).1 = (label g v).1 ∧ (label g u).2 ≠ (label g v).2 := by
  simp [oppositeSides,and_assoc]

theorem checked_exact {g : Instance Nat} : checked g = true ↔
    ∀ u ∈ g.1.flatten, ∀ v ∈ g.1.flatten, Adjacent g.2 u v ↔ oppositeSides g u v = true := by
  simp only [checked,List.all_eq_true,beq_iff_eq]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    Bool.eq_iff_iff.trans ⟨fun h => adjacent_exact.symm.trans h,fun h => adjacent_exact.trans h⟩

def kept (g : Instance Nat) : List (List Nat) := g.1.filter (fun B => B.all (used g))

def projected (g : Instance Nat) : CNF Nat := (kept g).map (fun B => (B.map (label g)).dedup)

def quotient (g : Instance Nat) : CNF Nat :=
  (projected g).filter (fun r => !SignedPropagationSubstitution.tautology r)

private theorem row_exact (g : Instance Nat) (a : Nat → Bool) (B : List Nat) :
    Clause.eval a ((B.map (label g)).dedup) = true ↔
      ∃ v ∈ B, a (label g v).1 = (label g v).2 := by
  simp only [Clause.eval_eq_true_iff,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨l,⟨v,inB,rfl⟩,yes⟩
    exact ⟨v,inB,yes⟩
  · rintro ⟨v,inB,yes⟩
    exact ⟨label g v,⟨v,inB,rfl⟩,yes⟩

theorem projected_exact {g : Instance Nat} (sound : checked g = true) :
    (projected g).Satisfiable ↔ HasTransversal g := by
  have pair := checked_exact.mp sound
  constructor
  · rintro ⟨a,model⟩
    let pick (v : Nat) := g.1.flatten.contains v && (!used g v || (a (label g v).1 == (label g v).2))
    refine ⟨pick,?_,?_⟩
    · intro B inBlocks
      by_cases all : B.all (used g) = true
      · have inKept : B ∈ kept g := List.mem_filter.mpr ⟨inBlocks,all⟩
        have inProjected : (B.map (label g)).dedup ∈ projected g := List.mem_map_of_mem inKept
        obtain ⟨v,inB,yes⟩ := (row_exact g a B).mp ((CNF.eval_eq_true_iff ..).mp model _ inProjected)
        have live := List.contains_iff_mem.mpr (List.mem_flatten.mpr ⟨B,inBlocks,inB⟩)
        refine ⟨v,inB,?_⟩
        simp only [pick,Bool.and_eq_true]
        exact ⟨live,by simp [yes]⟩
      · have existsFree : ∃ v ∈ B, used g v = false := by
          by_contra noFree
          apply all
          apply List.all_eq_true.mpr
          intro v inB
          cases h : used g v
          · exact (noFree ⟨v,inB,h⟩).elim
          · rfl
        obtain ⟨v,inB,free⟩ := existsFree
        have live := List.contains_iff_mem.mpr (List.mem_flatten.mpr ⟨B,inBlocks,inB⟩)
        refine ⟨v,inB,?_⟩
        simp only [pick,Bool.and_eq_true]
        exact ⟨live,by simp [free]⟩
    · rintro ⟨u,v⟩ edge selected
      apply Bool.eq_false_iff.mpr
      intro other
      simp only [pick,Bool.and_eq_true,List.contains_iff_mem] at selected other
      obtain ⟨liveU,liveV,same,different⟩ := opposite_exact.mp ((pair u selected.1 v other.1).mp (Or.inl edge))
      have left : a (label g u).1 = (label g u).2 := by simpa [liveU] using selected.2
      have right : a (label g v).1 = (label g v).2 := by simpa [liveV] using other.2
      exact different (left.symm.trans ((congrArg a same).trans right))
  · rintro ⟨pick,hits,independent⟩
    classical
    let a (n : Nat) := decide (∃ u ∈ g.1.flatten, used g u = true ∧ pick u = true ∧ label g u = (n,true))
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r usedRow
    obtain ⟨B,inKept,rfl⟩ := List.mem_map.mp usedRow
    obtain ⟨inBlocks,all⟩ := List.mem_filter.mp inKept
    obtain ⟨v,inB,chosen⟩ := hits B inBlocks
    have vLive := List.mem_flatten.mpr ⟨B,inBlocks,inB⟩
    have vUsed := List.all_eq_true.mp all v inB
    apply (row_exact g a B).mpr
    refine ⟨v,inB,?_⟩
    by_cases sign : (label g v).2 = true
    · rw [sign]
      exact decide_eq_true ⟨v,vLive,vUsed,chosen,Prod.ext rfl sign⟩
    · rw [Bool.eq_false_iff.mpr sign]
      apply Bool.eq_false_iff.mpr
      intro existsOn
      obtain ⟨u,uLive,uUsed,on,code⟩ := of_decide_eq_true existsOn
      have roots := congrArg Prod.fst code
      have same : (label g u).1 = (label g v).1 := roots
      have different : (label g u).2 ≠ (label g v).2 := by simpa [congrArg Prod.snd code] using Ne.symm sign
      have conflict := (pair u uLive v vLive).mpr (opposite_exact.mpr ⟨uUsed,vUsed,same,different⟩)
      rcases conflict with left | right
      · have impossible := independent (u,v) left on
        simp [chosen] at impossible
      · have impossible := independent (v,u) right chosen
        simp [on] at impossible

theorem quotient_exact {g : Instance Nat} (sound : checked g = true) :
    (quotient g).Satisfiable ↔ HasTransversal g := by
  refine Iff.trans ?_ (projected_exact sound)
  apply exists_congr
  intro a
  simp only [CNF.eval_eq_true_iff,quotient,List.mem_filter]
  constructor
  · intro h r inRows
    cases t : SignedPropagationSubstitution.tautology r
    · exact h r ⟨inRows,by simp [t]⟩
    · exact SignedPropagationSubstitution.tautology_true r a t
  · exact fun h r hr => h r hr.1

end CanonicalResidual.ConflictTransversal.Orientation

#print axioms CanonicalResidual.ConflictTransversal.Orientation.quotient_exact
