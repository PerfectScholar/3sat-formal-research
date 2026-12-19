import ResidualBinaryBankFactoring
import ResidualIncidenceSaturatedRelative

namespace CanonicalResidual.BinaryBankHull.Factoring

open Cslib.Logic.PL
open BoundaryStates (Fits)

def pack (tag : Nat) (us : Banks) : FourCube.Quad :=
  (IncidenceSaturated.cube tag (us.getD 0 []),IncidenceSaturated.cube tag (us.getD 1 []),
   IncidenceSaturated.cube tag (us.getD 2 []),IncidenceSaturated.cube tag (us.getD 3 []))

theorem pack_exact {us : Banks} (four : us.length = 4)
    (thin : ∀ u ∈ us,∀ r ∈ u,r.length ≤ 1) (tag : Nat) (a : Nat → Bool) :
    FourCube.Models (pack tag us) a ↔ Models us a := by
  obtain _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨z,_ | ⟨extra,rest⟩⟩⟩⟩⟩ := us <;>
    simp_all only [List.length_nil,List.length_cons,Nat.reduceAdd,Nat.succ.injEq,
      Nat.add_eq_zero_iff,Nat.reduceEqDiff, and_false]
  have short (f : CNF Nat) (used : f ∈ [u,v,w,z]) :
      Fits a (IncidenceSaturated.cube tag f) ↔ f.eval a = true :=
    IncidenceSaturated.cube_exact tag (thin f used) a
  change FourCube.Models (IncidenceSaturated.cube tag u,IncidenceSaturated.cube tag v,
    IncidenceSaturated.cube tag w,IncidenceSaturated.cube tag z) a ↔ Models [u,v,w,z] a
  simp only [FourCube.Models,FourCube.terms,Models,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_or_imp]
  simp only [exists_eq_left,short u (by simp),short v (by simp),short w (by simp),short z (by simp)]
  
def translate (p : Nat × Output) : Option (CNF Nat) :=
  (FourCube.Relative.synth (p.2.1,pack p.1 p.2.2)).map (p.2.1 ++ ·)

def compileFour (p : Nat × Banks) : Option (CNF Nat) :=
  if p.2.length == 4 then
    match factor p.2 with
    | none => none
    | some out => translate (p.1,out)
  else none

theorem compile_four_exact {p : Nat × Banks} {g : CNF Nat} (hit : compileFour p = some g) :
    (∀ r ∈ g,r.length ≤ 3) ∧ ∀ a : Nat → Bool, g.eval a = true ↔ Models p.2 a := by
  unfold compileFour at hit
  split at hit
  · rename_i four
    have length₄ := beq_iff_eq.mp four
    cases factored : factor p.2 with
    | none => simp [factored] at hit
    | some out =>
      simp only [factored,translate] at hit
      obtain ⟨summary,built,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨binary,unit,len,_,_,split⟩ := factor_exact factored
      have spec := FourCube.Relative.synth_exact built
      refine ⟨?_,?_⟩
      · intro r used
        rcases List.mem_append.mp used with kept | added
        · exact (binary r kept).trans (by decide)
        · exact spec.1 r added
      · intro a
        rw [CNF.eval_append,Bool.and_eq_true,split a]
        constructor
        · rintro ⟨frame,model⟩
          exact ⟨frame,(pack_exact (len.trans length₄) unit p.1 a).mp ((spec.2.2 a frame).mp model)⟩
        · rintro ⟨frame,model⟩
          exact ⟨frame,(spec.2.2 a frame).mpr ((pack_exact (len.trans length₄) unit p.1 a).mpr model)⟩
  · contradiction

end CanonicalResidual.BinaryBankHull.Factoring

namespace CanonicalResidual.IncidenceSaturated.BinaryBranches

open Cslib.Logic.PL
open BinaryBankHull (Banks Models)
open BinaryBankHull.Factoring (compileFour compile_four_exact)

def withExterior (d : Input × CNF Nat) : Banks :=
  [d.2 ++ frame d.1 false false,d.2 ++ frame d.1 false true,
   d.2 ++ frame d.1 true false,d.2 ++ frame d.1 true true]

def banks (p : Input) : Banks := withExterior (p,Relative.exteriorBinary p)

theorem banks_binary {p : Input} (ne : p.2.1 ≠ p.2.2) (width : ∀ r ∈ p.1,r.length ≤ 3) :
    ∀ f ∈ banks p,∀ r ∈ f,r.length ≤ 2 := by
  have branch (x y : Bool) : ∀ r ∈ Relative.exteriorBinary p ++ frame p x y,r.length ≤ 2 := by
    intro r used
    rcases List.mem_append.mp used with left | right
    · exact Relative.exterior_width p r left
    · exact frames_binary_of_width ne width x y r right
  intro f used
  simp only [banks,withExterior,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl
  · exact branch false false
  · exact branch false true
  · exact branch true false
  · exact branch true true
  
theorem banks_eval (p : Input) (a : Nat → Bool) :
    Models (banks p) a ↔ (Relative.exteriorBinary p).eval a = true ∧
      ∃ x y : Bool,(touched p).eval (fill p a x y) = true := by
  have phase (x y : Bool) :
      (frame p x y).eval a = (touched p).eval (fill p a x y) := by
    rw [frame,CNF.eval_restrict,CNF.eval_restrict,fill]
  simp only [Models,banks,withExterior,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,
    exists_eq_left,CNF.eval_append,Bool.and_eq_true,phase,Bool.exists_bool]
  tauto

def compile (p : Input) : Option (CNF Nat) :=
  if p.2.1 != p.2.2 then (compileFour (p.2.1,banks p)).map (finish p) else none

private theorem unpack {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∃ h,p.2.1 ≠ p.2.2 ∧ compileFour (p.2.1,banks p) = some h ∧ finish p h = g := by
  unfold compile at hit
  split at hit
  · rename_i ok
    obtain ⟨h,someH,isG⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨h,bne_iff_ne.mp ok,someH,isG⟩
  · contradiction

theorem compile_exact {p : Input} {g : CNF Nat} (hit : compile p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b,(∀ v ∉ pairNames p,b v = a v) ∧ p.1.eval b = true := by
  obtain ⟨h,ne,found,rfl⟩ := unpack hit
  apply finish_from_frames ne _ a
  intro x kept
  exact ((compile_four_exact found).2 x).trans ((banks_eval p x).trans
    (and_iff_right (Relative.exterior_agrees p x kept)))

theorem compile_sat {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (compile_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(compile_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem compile_width {p : Input} {g : CNF Nat} (hit : compile p = some g)
    (width : ∀ r ∈ p.1,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨h,_,found,rfl⟩ := unpack hit
  exact Ternary.finish_width p h width (compile_four_exact found).1

theorem compile_removes {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∀ v ∈ pairNames p,v ∉ g.vars := by
  obtain ⟨h,_,_,rfl⟩ := unpack hit
  exact Ternary.finish_removes p h

end CanonicalResidual.IncidenceSaturated.BinaryBranches
