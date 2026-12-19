import ResidualScopeMomentBallSearch
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! Disjoint positive ternary clauses hide every source input from the fixed-degree hull test. -/
namespace CanonicalResidual.PinSummary.MomentBall

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Partial (supportRow)

def paddingRow (i : Nat) : Clause Nat := [(3*i,true),(3*i+1,true),(3*i+2,true)]

def padding (d : Nat) : CNF Nat := (List.range (d+1)).map paddingRow

def pad (d : Nat) (f : CNF Nat) : CNF Nat :=
  padding d ++ f.relabel (fun v => v + 3*(d+1))

theorem pad_sat (d : Nat) (f : CNF Nat) : (pad d f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    change (padding d ++ f.relabel _).eval a = true at yes
    rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel] at yes
    exact ⟨_,yes.2⟩
  · rintro ⟨x,yes⟩
    let a (v : Nat) := if v < 3*(d+1) then true else x (v-3*(d+1))
    have same : a ∘ (fun v => v + 3*(d+1)) = x := by
      funext v
      simp [a]
    have tail : (f.relabel (fun v => v + 3*(d+1))).eval a = true := by
      rwa [CNF.eval_relabel,same]
    have front : (padding d).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨i,ok,rfl⟩ := List.mem_map.mp used
      have below : 3*i < 3*(d+1) := by have := List.mem_range.mp ok; omega
      simp [paddingRow,Clause.eval_cons,Literal.eval,a,below]
    exact ⟨a,by simp only [pad,CNF.eval_append,front,tail,Bool.and_self]⟩

theorem pad_width (d : Nat) (f : CNF Nat) (bound : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) :
    ∀ r ∈ pad d f, (r : Clause Nat).length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with front | tail
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp front
    simp [paddingRow]
  · obtain ⟨c,seen,rfl⟩ := List.mem_map.mp tail
    simpa [Clause.relabel] using bound c seen

theorem pad_poly (d : Nat) : ComputableInPolyTime (pad d) encCNF encCNF := by
  have shift : ComputableInPolyTime (fun v : Nat => v + 3*(d+1)) encNat encNat :=
    binary_add' id' (const _)
  exact listAppend' (const (padding d)) (CNF.computableInPolyTime_relabel shift)

theorem pad_full (d : Nat) (f : CNF Nat) : degreeHull d (pad d f) = ⊤ := by
  classical
  let q := pad d f
  change summary (monomialFeatures (frame q).length d) (finiteFalsifiers q) = ⊤
  apply ball_in_falsifiers_forces_full (fun _ => false)
  rintro _ ⟨s,rfl⟩
  change q.eval (decode q (translate (fun _ => false) (supportRow s.val))) = false
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have witnesses (i : Fin (d+1)) :
      ∃ j : Fin (frame q).length, j ∈ s.val ∧ 3*i.val ≤ readName q j ∧ readName q j < 3*i.val+3 := by
    have row : paddingRow i.val ∈ q :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
    have tested := (CNF.eval_eq_true_iff ..).mp yes _ row
    obtain ⟨l,seen,hit⟩ := (Clause.eval_eq_true_iff ..).mp tested
    have used : l.1 ∈ frame q := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,row,l.2,seen⟩)
    have block : l.2 = true ∧ 3*i.val ≤ l.1 ∧ l.1 < 3*i.val+3 := by
      simp only [paddingRow,List.mem_cons,List.not_mem_nil,or_false] at seen
      rcases seen with rfl | rfl | rfl <;> exact ⟨rfl,by omega,by omega⟩
    have picked : rank q used ∈ s.val := by
      rw [block.1,decode_rank q _ used] at hit
      simpa [translate,supportRow] using hit
    exact ⟨rank q used,picked,by simpa only [readName_rank] using block.2.1,
      by simpa only [readName_rank] using block.2.2⟩
  let embeds : Fin (d+1) → s.val := fun i => ⟨(witnesses i).choose,(witnesses i).choose_spec.1⟩
  have injective : Function.Injective embeds := by
    intro i j eq
    have same : readName q (witnesses i).choose = readName q (witnesses j).choose :=
      congrArg (fun x : s.val => readName q x.val) eq
    obtain ⟨_,loI,hiI⟩ := (witnesses i).choose_spec
    obtain ⟨_,loJ,hiJ⟩ := (witnesses j).choose_spec
    apply Fin.ext
    omega
  have count := Fintype.card_le_of_injective embeds injective
  rw [Fintype.card_fin,Fintype.card_coe] at count
  have size := s.property
  omega

def FullSAT (d : Nat) : Set (CNF Nat) :=
  {f | (∀ r ∈ f, (r : Clause Nat).length ≤ 3) ∧ degreeHull d f = ⊤ ∧ f.Satisfiable}

theorem full_hull_hard (d : Nat) : NPHard encCNF (FullSAT d) :=
  ThreeSAT_npComplete.2.trans
    ⟨pad d,pad_poly d,fun f =>
      ⟨fun yes => ⟨pad_width d f yes.1,pad_full d f,(pad_sat d f).mpr yes.2⟩,
        fun yes => ⟨by
          intro r seen
          have maps : r.relabel (fun v => v + 3*(d+1)) ∈ pad d f :=
            List.mem_append_right _ (List.mem_map.mpr ⟨r,seen,rfl⟩)
          simpa [Clause.relabel] using yes.1 _ maps,
          (pad_sat d f).mp yes.2.2⟩⟩⟩

end CanonicalResidual.PinSummary.MomentBall
