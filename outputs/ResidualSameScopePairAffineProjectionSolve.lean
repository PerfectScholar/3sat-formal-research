import ResidualSameScopePairAffineProjection

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Equations)
open PhaseJoin.AffineWidthTwo (negate negate_exact)

set_option maxRecDepth 8500
set_option maxHeartbeats 2350000

def solveSummary (context : Equations) (s : Summary) : Bool :=
  s.2.any fun e => XORSAT.solve (negate e :: (context ++ s.1))

theorem solveSummary_exact (context : Equations) (s : Summary) :
    solveSummary context s = true ↔ ∃ a : Nat → Bool,context.Holds a ∧ Models s a := by
  simp only [solveSummary,List.any_eq_true,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,
    Models,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append,negate_exact]
  constructor
  · rintro ⟨e,used,a,ne,main,keep⟩
    exact ⟨a,main,keep,fun banned => ne (banned e used)⟩
  · rintro ⟨a,main,keep,notBanned⟩
    classical
    have h : ∃ e ∈ s.2,¬ e.Holds a := by push Not at notBanned; exact notBanned
    obtain ⟨e,used,ne⟩ := h
    exact ⟨e,used,a,ne,main,keep⟩

def run (input : Input) : Option Bool :=
  if (XORSAT.labels input.2).contains input.1.1.1 then none
  else (extract input.1).map (solveSummary input.2)

private theorem patch_context {f : Equations} {x : Nat}
    (fresh : x ∉ XORSAT.labels f) (a : Nat → Bool) (s : Bool) :
    f.Holds (patch x a s) ↔ f.Holds a := by
  have same (e : PhaseJoin.AffineRows.Eqn) (h : e ∈ f) : e.Holds (patch x a s) ↔ e.Holds a := by
    have mapEq : e.vars.map (patch x a s) = e.vars.map a := by
      apply List.map_congr_left
      intro v hv
      have ne : v ≠ x := by
        intro eq
        subst v
        exact fresh (XORSAT.mem_labels.mpr ⟨e,h,hv⟩)
      simp [patch,ne]
    simp only [AffineEquation.Holds,mapEq]
  constructor
  · exact fun model e he => (same e he).mp (model e he)
  · exact fun model e he => (same e he).mpr (model e he)

theorem run_exact {q : Input} {bit : Bool} (hit : run q = some bit) :
    bit = true ↔ ∃ a : Nat → Bool,q.2.Holds a ∧ Fits q.1.2.1 a ∧ Fits q.1.2.2 a := by
  unfold run at hit
  split at hit
  · contradiction
  · rename_i fresh
    have hf : q.1.1.1 ∉ XORSAT.labels q.2 := by simpa using fresh
    cases found : extract q.1 with
    | none => simp [found] at hit
    | some s =>
      have out : solveSummary q.2 s = bit := by simpa [found] using hit
      rw [← out,solveSummary_exact]
      constructor
      · rintro ⟨a,model,allowed⟩
        obtain ⟨v,left,right⟩ := (extract_exact found a).mp allowed
        exact ⟨_,(patch_context hf a v).mpr model,left,right⟩
      · rintro ⟨a,model,left,right⟩
        have fixed : patch q.1.1.1 a (a q.1.1.1) = a := by
          funext v
          by_cases h : v = q.1.1.1 <;> simp [patch,h]
        exact ⟨a,model,(extract_exact found a).mpr ⟨a q.1.1.1,by rwa [fixed],by rwa [fixed]⟩⟩

def fromCNF (q : (Frame × CNF Nat) × Equations) : Option Bool :=
  if NAE.SharedSelectors.widthCheck q.1.2 then
    match tables q.1.2 with
    | [l,r] => run ((q.1.1,(l,r)),q.2)
    | _ => none
  else none

theorem fromCNF_exact {q : (Frame × CNF Nat) × Equations} {bit : Bool}
    (hit : fromCNF q = some bit) :
    bit = true ↔ ∃ a : Nat → Bool,q.2.Holds a ∧ q.1.2.eval a = true := by
  unfold fromCNF at hit
  split at hit
  · rename_i checked
    have width : ∀ r ∈ q.1.2,r.length ≤ 3 := by
      simpa [NAE.SharedSelectors.widthCheck,List.all_eq_true] using checked
    split at hit
    · rename_i l r same
      have shape (a : Nat → Bool) : Fits l a ∧ Fits r a ↔ q.1.2.eval a = true := by
        rw [← tables_exact width, same]
        simp [Holds]
      exact (run_exact hit).trans (exists_congr fun a => and_congr_right fun _ => shape a)
    · simp at hit
  · contradiction

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

