import ResidualSplitPathBinaryDomain
import ResidualSplitPathBranchAgreementClosure

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows mem_local)
open AutarkyWidth (Autarky)
open BranchAgreement (Lit Facts mark ban Holds ConsistentWith)
open CanonicalResidual.PinSummary.ExteriorScope

def encoded (scope : Names) (a : Nat → Bool) (k : Nat) : Bool :=
  scope.contains (k/3) && (k%3 == 0 || (a (k/3) == (k%3 == 2)))

@[simp] theorem encoded_present (scope : Names) (a : Nat → Bool) (v : Nat) (b : Bool) :
    encoded scope a (present v b).1 = scope.contains v := by
  have q : (3*v)/3 = v := by omega
  have r : (3*v)%3 = 0 := by omega
  simp [encoded,present,q,r]

@[simp] theorem encoded_paid (scope : Names) (a : Nat → Bool) (l : Lit) (b : Bool) :
    encoded scope a (paid l b).1 = (scope.contains l.1 && (a l.1 == l.2)) := by
  rcases l with ⟨v,sign⟩
  have q₁ : (3*v+1)/3 = v := by omega
  have q₂ : (3*v+2)/3 = v := by omega
  have r₁ : (3*v+1)%3 = 1 := by omega
  have r₂ : (3*v+2)%3 = 2 := by omega
  cases sign <;> simp [encoded,paid,q₁,q₂,r₁,r₂]

private theorem eval_lit (a : Nat → Bool) (l : Lit) : l.eval a = true ↔ a l.1 = l.2 :=
  beq_iff_eq

@[simp] private theorem present_sign (v : Nat) (b : Bool) : (present v b).2 = b := rfl
@[simp] private theorem paid_sign (l : Lit) (b : Bool) : (paid l b).2 = b := rfl

private theorem link_model (scope : Names) (a : Nat → Bool) (v : Nat) :
    (links v).eval (encoded scope a) = true := by
  by_cases h : v ∈ scope <;> cases b : a v <;>
    simp [links,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,b]

theorem compile_lifts {f : CNF Nat} {scope : Names} {a : Nat → Bool}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a) :
    (compile f).eval (encoded scope a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  rcases List.mem_append.mp used with link | row
  · obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp link
    exact (CNF.eval_eq_true_iff ..).mp (link_model scope a v) c hv
  · obtain ⟨r,hr,part⟩ := List.mem_flatMap.mp row
    rcases List.mem_append.mp part with obligation | denial
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp obligation
      apply (Clause.eval_eq_true_iff ..).mpr
      by_cases on : l.1 ∈ scope
      · obtain ⟨q,hq,inScope,sign⟩ := valid r hr ⟨l,hl,List.mem_toFinset.mpr on⟩
        refine ⟨paid q true,List.mem_cons_of_mem _ (List.mem_map_of_mem hq),?_⟩
        simp [sign,List.mem_toFinset.mp inScope]
      · exact ⟨present l.1 false,List.mem_cons_self,by simp [on]⟩
    · by_cases size : r.length = 3
      · have eq : c = r.map (fun l => present l.1 false) := by simpa [widths,size] using denial
        subst c
        have missing : ∃ l ∈ r, l.1 ∉ scope := by
          classical
          by_contra no
          push Not at no
          have alive : r ≠ [] := fun h => by simp [h] at size
          obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ alive
          have on := width r (mem_local.mpr ⟨hr,l,hl,no l hl⟩)
          have kept : trim scope r = r :=
            List.filter_eq_self.mpr (fun q hq => List.contains_iff_mem.mpr (no q hq))
          rw [kept,size] at on
          omega
        obtain ⟨l,hl,off⟩ := missing
        exact (Clause.eval_eq_true_iff ..).mpr
          ⟨present l.1 false,List.mem_map_of_mem hl,by simp [off]⟩
      · simp [widths,size] at denial

theorem pins_fit {scope : Names} {a : Nat → Bool} {s : Facts}
    (known : ConsistentWith scope a s) : GuardAnchorChain.Fits (s.flatMap pinsOf) (encoded scope a) := by
  intro l inPins
  obtain ⟨⟨flag,⟨v,b⟩⟩,used,pin⟩ := List.mem_flatMap.mp inPins
  have hh := known _ used
  apply (eval_lit ..).mpr
  cases flag
  · have h : v ∈ scope ∧ a v = b := hh
    simp only [pinsOf,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at pin
    rcases pin with rfl | rfl | rfl <;>
      cases b <;> simp [h.1,h.2,Std.Sat.Literal.negate]
  · have h : v ∉ scope := hh
    simp only [pinsOf,ite_true,List.mem_cons,List.not_mem_nil,or_false] at pin
    rcases pin with rfl | rfl | rfl <;> simp [h]

theorem conditioned_lifts {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : ConsistentWith scope a s) : (condition (compile f) s).eval (encoded scope a) = true :=
  (GuardAnchorChain.condition_exact ..).mpr ⟨pins_fit known,compile_lifts width valid⟩

theorem frame_lifts {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : ConsistentWith scope a s) : (frame (compile f) s).eval (encoded scope a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp (conditioned_lifts width valid known) r (List.mem_filter.mp hr).1

theorem rejected_sign_sound {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts} {l : Lit}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : ConsistentWith scope a s)
    (rejected : candidateDead (SeedBoundary.setup f) (compile f) s l = true) :
    ¬ (l.1 ∈ scope ∧ a l.1 = l.2) := by
  rintro ⟨inside,sign⟩
  have h := BranchAgreement.split_sound width valid known inside sign
  exact (dead_exact ..).mp rejected ⟨_,frame_lifts width valid h⟩

theorem omissions_safe {f : CNF Nat} {scope : Names} {a : Nat → Bool} {s : Facts}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (known : ConsistentWith scope a s) {v : Nat}
    (hit : v ∈ omissions (SeedBoundary.setup f) (compile f) s) : v ∉ scope := by
  intro inside
  obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2
  cases h : a v
  · exact rejected_sign_sound width valid known (l := (v,false)) low ⟨inside,h⟩
  · exact rejected_sign_sound width valid known (l := (v,true)) high ⟨inside,h⟩

theorem close_sound {f : CNF Nat} {scope : Names} {a : Nat → Bool} {p : Lit}
    (width : BinaryBody f scope) (valid : Autarky f scope.toFinset a)
    (inside : p.1 ∈ scope) (sign : a p.1 = p.2) :
    ConsistentWith scope a (close (SeedBoundary.setup f) (compile f) p) := by
  have earlier := BranchAgreement.close_sound width valid inside sign
  intro e used
  rcases List.mem_append.mp used with old | fresh
  · exact earlier _ old
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp fresh
    exact omissions_safe width valid earlier hv

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
