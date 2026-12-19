import ResidualBinaryJoinedDeniedStarsLinear
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.BinaryJoinedDeniedStars.GatedImage

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 1850000

def home (v : Nat) : Nat := 2*v+2

def glue (i : Nat) : Nat := 2*i+1

def lifted (l : Lit) : Lit := (home l.1,l.2)

def guardRow (p : Row × Nat) : Rows :=
  match p.1 with
  | [a] => [[(0,false),lifted a,lifted a]]
  | [a,b] => [[(0,false),lifted a,lifted b]]
  | [a,b,c] => [[(0,false),lifted a,(glue p.2,true)],[(glue p.2,false),lifted b,lifted c]]
  | _ => [[(0,false),(0,false),(0,false)]]

def guarded (f : Rows) : Rows := f.zipIdx.flatMap guardRow

theorem guarded_width (f : Rows) : ∀ r ∈ guarded f,r.length = 3 := by
  intro r hr
  obtain ⟨⟨s,i⟩,_,h⟩ := List.mem_flatMap.mp hr
  rcases s with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;>
    simp [guardRow] at h <;> aesop

@[simp] private theorem lift_eval (a : Nat → Bool) (l : Lit) :
    Literal.eval a (lifted l) = Literal.eval (a ∘ home) l := rfl

@[simp] private theorem true_lit (a : Nat → Bool) (v : Nat) : Literal.eval a (v,true) = a v := by
  simp [Literal.eval]

@[simp] private theorem false_lit (a : Nat → Bool) (v : Nat) : Literal.eval a (v,false) = !a v := by
  cases h : a v <;> simp [Literal.eval,h]

private theorem row_projects (r : Row) (i : Nat) {b : Nat → Bool} (enabled : b 0 = true)
    (yes : (guardRow (r,i)).eval b = true) :
    r.length ≤ 3 ∧ r.eval (b ∘ home) = true := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals simp [guardRow,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,enabled] at yes ⊢
  all_goals try assumption
  cases h : b (glue i) <;> simp_all

private def setup (f : Rows) (a : Nat → Bool) (z : Bool) (v : Nat) : Bool :=
  if v = 0 then z else if v % 2 = 0 then a (v/2-1)
  else z && !(Literal.eval a ((f.getD (v/2) []).headD (0,false)))

@[simp] private theorem setup_zero (f : Rows) (a : Nat → Bool) (z : Bool) :
    setup f a z 0 = z := rfl

private theorem setup_home (f : Rows) (a : Nat → Bool) (z : Bool) :
    setup f a z ∘ home = a := by
  funext v
  have ne : home v ≠ 0 := by unfold home; omega
  have even : home v % 2 = 0 := by unfold home; omega
  have recover : home v / 2 - 1 = v := by unfold home; omega
  simp [setup,ne,even,recover]

private theorem setup_glue {f : Rows} {r : Row} {i : Nat} (used : (r,i) ∈ f.zipIdx)
    (a : Nat → Bool) (z : Bool) :
    setup f a z (glue i) = (z && !(Literal.eval a (r.headD (0,false)))) := by
  have ne : glue i ≠ 0 := by unfold glue; omega
  have odd : glue i % 2 ≠ 0 := by unfold glue; omega
  have recover : glue i / 2 = i := by unfold glue; omega
  simp [setup,ne,odd,recover,List.getD_eq_getElem?_getD,List.mem_zipIdx_iff_getElem?.mp used]

private theorem guard_build (f : Rows) (a : Nat → Bool) (z : Bool)
    (ready : z = true → ∀ r ∈ f,r.length ≤ 3 ∧ r.eval a = true) :
    (guarded f).eval (setup f a z) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨s,i⟩,hs,h⟩ := List.mem_flatMap.mp hr
  have values := setup_home f a z
  have wire := setup_glue hs a z
  suffices all : (guardRow (s,i)).eval (setup f a z) = true from
    (CNF.eval_eq_true_iff ..).mp all r h
  have source := List.fst_mem_of_mem_zipIdx hs
  cases z
  · rcases s with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;>
      simp [guardRow,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,values,wire]
  · obtain ⟨width,model⟩ := ready rfl s source
    rcases s with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
    all_goals simp [Clause.eval_cons,Clause.eval_nil] at width model
    all_goals simp [guardRow,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,values,wire] at *
    all_goals first | assumption | omega

theorem guard_phase (f : Rows) (z : Bool) :
    (∃ b : Nat → Bool, b 0 = z ∧ (guarded f).eval b = true) ↔ z = false ∨ f ∈ ThreeSAT := by
  constructor
  · rintro ⟨b,bz,model⟩
    cases z
    · exact .inl rfl
    · right
      have cover (r : Row) (hr : r ∈ f) : r.length ≤ 3 ∧ r.eval (b ∘ home) = true := by
        obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp hr
        have listed : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
        apply row_projects r i bz
        exact (CNF.eval_eq_true_iff ..).mpr (fun s hs =>
          (CNF.eval_eq_true_iff ..).mp model s (List.mem_flatMap.mpr ⟨(r,i),listed,hs⟩))
      exact ⟨fun r hr => (cover r hr).1,b ∘ home,
        (CNF.eval_eq_true_iff ..).mpr (fun r hr => (cover r hr).2)⟩
  · rintro (off | ⟨thin,a,model⟩)
    · exact ⟨setup f (fun _ => false) z,rfl,guard_build f _ z (by simp [off])⟩
    · exact ⟨setup f a z,rfl,guard_build f a z (fun _ r hr =>
        ⟨thin r hr,(CNF.eval_eq_true_iff ..).mp model r hr⟩)⟩

#print axioms guarded_width
#print axioms guard_phase

end CanonicalResidual.BinaryJoinedDeniedStars.GatedImage
