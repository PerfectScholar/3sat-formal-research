import ResidualColourNeighbourhoodBoundaryNAENeutralLinearWires
import SignedPropagationSubstitution

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

open Cslib.Logic.PL
open TwoTerminal (localRows)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

structure Site where
  left : Nat
  right : Nat
  trigger : Nat
  start : Nat

def address (s : Site) (k : Nat) : Nat := if k = 0 then s.left else if k = 1 then s.right else s.start + (k - 2)

def labeling (s : Site) (k : Nat) : Nat × Bool := (address s k,k == 2)

def body (s : Site) : Formula := template.map (fun r => r.map (SignedPropagationSubstitution.rename (labeling s)))

def gate (s : Site) : Row := [(s.left,true),(s.start,true),(s.trigger,true)]

def block (s : Site) : Formula := gate s :: body s

def read (s : Site) (a : Nat → Bool) : Nat → Bool := SignedPropagationSubstitution.restore (labeling s) a

private theorem renamed_eval (s : Site) (a : Nat → Bool) (l : Lit) :
    (SignedPropagationSubstitution.rename (labeling s) l).eval a = l.eval (read s a) := by
  simpa only [List.map_cons,List.map_nil,Clause.eval_cons,Clause.eval_nil,Bool.or_false,read] using
    SignedPropagationSubstitution.eval_rename_clause (labeling s) a [l]

def localNames (s : Site) (h : List Nat) : List Nat := (List.range 7).filter (fun k => h.contains (address s k))

private theorem mem_localNames {s : Site} {h : List Nat} {k : Nat} :
    k ∈ localNames s h ↔ k < 7 ∧ address s k ∈ h := by simp [localNames]

theorem support_body {s : Site} {f : Formula} {h : List Nat} {a : Nat → Bool}
    (included : body s ⊆ f) (cert : Supported f h a) : Supported template (localNames s h) (read s a) := by
  intro r used
  obtain ⟨source,l,hl,mark⟩ := TwoTerminal.mem_local.mp used
  let name := SignedPropagationSubstitution.rename (labeling s)
  have found : r.map name ∈ f := included (List.mem_map_of_mem source)
  have image : name l ∈ r.map name := List.mem_map_of_mem hl
  have inside : (name l).1 ∈ h := (mem_localNames.mp mark).2
  have touched := TwoTerminal.mem_local.mpr ⟨found,name l,image,inside⟩
  obtain ⟨⟨u,hu,uIn,yes⟩,⟨v,hv,vIn,no⟩⟩ := (mixed_pair_iff h a _).mp (cert _ touched)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  exact (mixed_pair_iff ..).mpr
    ⟨⟨p,hp,mem_localNames.mpr ⟨template_bounds source hp,uIn⟩,(renamed_eval s a p).symm.trans yes⟩,
     ⟨q,hq,mem_localNames.mpr ⟨template_bounds source hq,vIn⟩,(renamed_eval s a q).symm.trans no⟩⟩

theorem block_forces {s : Site} {f : Formula} {h : List Nat} {a : Nat → Bool}
    (included : block s ⊆ f) (cert : Supported f h a)
    (hit : s.trigger ∈ h ∨ ∃ k : Fin 7, address s k.val ∈ h) :
    s.left ∈ h ∧ s.right ∈ h ∧ s.start ∈ h ∧ a s.left = a s.right ∧ a s.left = !(a s.start) := by
  have containsBody : body s ⊆ f := fun _ used => included (List.mem_cons_of_mem _ used)
  have localSeed : ∃ k : Fin 7, address s k.val ∈ h := by
    rcases hit with triggered | localHit
    · by_cases left : s.left ∈ h
      · exact ⟨0,by simpa [address] using left⟩
      · by_cases spare : s.start ∈ h
        · exact ⟨2,by simpa [address] using spare⟩
        · have touched : gate s ∈ localRows f h :=
            TwoTerminal.mem_local.mpr ⟨included List.mem_cons_self,(s.trigger,true),by simp [gate],triggered⟩
          obtain ⟨⟨p,hp,inside,yes⟩,⟨q,hq,qIn,no⟩⟩ := (mixed_pair_iff h a _).mp (cert _ touched)
          have only {l : Lit} (used : l ∈ gate s) (kept : l.1 ∈ h) : l = (s.trigger,true) := by
            simp only [gate,List.mem_cons,List.mem_nil_iff,or_false] at used
            rcases used with rfl | rfl | rfl
            · exact (left kept).elim
            · exact (spare kept).elim
            · rfl
          rw [only hp inside] at yes
          rw [only hq qIn,yes] at no
          contradiction
    · exact localHit
  obtain ⟨k,live⟩ := localSeed
  have seed : k.val ∈ localNames s h := mem_localNames.mpr ⟨k.isLt,live⟩
  obtain ⟨h₀,h₁,h₂,e₁,e₂⟩ := forces_ports (support_body containsBody cert) ⟨k,seed⟩
  exact ⟨by simpa [address] using (mem_localNames.mp h₀).2,
    by simpa [address] using (mem_localNames.mp h₁).2,
    by simpa [address] using (mem_localNames.mp h₂).2,
    by simpa [read,labeling,address,SignedPropagationSubstitution.restore,SignedPropagationSubstitution.signedValue] using e₁,
    by simpa [read,labeling,address,SignedPropagationSubstitution.restore,SignedPropagationSubstitution.signedValue] using e₂⟩

theorem body_eval (s : Site) (a : Nat → Bool) : (body s).evalNAE a = template.evalNAE (read s a) := by
  have ordinary (b : Nat → Bool) : (body s).eval b = template.eval (read s b) := by
    apply Bool.eq_iff_iff.mpr
    rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    constructor
    · intro all r used
      rw [read,← SignedPropagationSubstitution.eval_rename_clause]
      exact all _ (List.mem_map_of_mem used)
    · intro all r used
      obtain ⟨q,listed,rfl⟩ := List.mem_map.mp used
      rw [SignedPropagationSubstitution.eval_rename_clause]
      exact all q listed
  have flip : read s (fun x => !(a x)) = fun x => !(read s a x) := by
    funext x
    by_cases changed : (labeling s x).2 = true <;>
      simp [read,SignedPropagationSubstitution.restore,SignedPropagationSubstitution.signedValue,changed]
  rw [CNF.evalNAE,CNF.evalNAE,ordinary,ordinary,flip]

theorem block_from_body {s : Site} {a : Nat → Bool} (model : (body s).evalNAE a = true) :
    (block s).evalNAE a = true := by
  have equal := (template_model_ports ((body_eval s a) ▸ model)).2
  have signs : a s.left = !(a s.start) := by
    simpa [read,labeling,address,SignedPropagationSubstitution.restore,SignedPropagationSubstitution.signedValue] using equal
  have row : Mix a (gate s) := by
    cases left : a s.left <;> cases right : a s.start <;>
      simp_all [Mix,gate,Clause.eval_cons,Literal.eval]
  apply (models_iff ..).mpr
  intro r used
  rcases List.mem_cons.mp used with rfl | later
  · exact row
  · exact (models_iff ..).mp model r later

def internal (s : Site) (x : Nat) : Prop := s.start ≤ x ∧ x < s.start + 5

def setInternal (s : Site) (a : Nat → Bool) (x : Nat) : Bool :=
  if s.start ≤ x ∧ x < s.start + 5 then !(a s.left) else a x

theorem set_internal_outside (s : Site) (a : Nat → Bool) {x : Nat} (away : ¬ internal s x) :
    setInternal s a x = a x := ite_eq_right away

private theorem read_set_internal {s : Site} {a : Nat → Bool}
    (left : ¬ internal s s.left) (right : ¬ internal s s.right) (equal : a s.left = a s.right)
    {k : Nat} (bound : k < 7) : read s (setInternal s a) k = extend (a s.left) k := by
  rcases Nat.lt_or_ge k 2 with small | large
  · have either : k = 0 ∨ k = 1 := by omega
    rcases either with rfl | rfl
    · exact set_internal_outside s a left
    · exact (set_internal_outside s a right).trans equal.symm
  · have after : s.start ≤ address s k ∧ address s k < s.start + 5 := by
      have nonzero : k ≠ 0 := by omega
      have notOne : k ≠ 1 := by omega
      simp only [address,nonzero,notOne,ite_false]
      omega
    by_cases hit : k = 2
    · subst k
      change (!(setInternal s a (address s 2))) = a s.left
      have inner : setInternal s a (address s 2) = !(a s.left) := ite_eq_left after
      rw [inner,Bool.not_not]
    · have late : ¬ k < 3 := by omega
      have flip : (k == 2) = false := Bool.eq_false_of_not_eq_true (fun yes => hit (beq_iff_eq.mp yes))
      simp [read,labeling,SignedPropagationSubstitution.restore,SignedPropagationSubstitution.signedValue,
        extend,late,setInternal,flip,after]

theorem block_extends {s : Site} {a : Nat → Bool}
    (left : ¬ internal s s.left) (right : ¬ internal s s.right) (equal : a s.left = a s.right) :
    (block s).evalNAE (setInternal s a) = true := by
  apply block_from_body
  rw [body_eval]
  have same : template.evalNAE (read s (setInternal s a)) = template.evalNAE (extend (a s.left)) := by
    apply CNF.evalNAE_congr
    intro k live
    obtain ⟨r,listed,b,used⟩ := CNF.mem_vars.mp live
    exact read_set_internal left right equal (template_bounds listed used)
  exact same.trans (extend_exact (a s.left))

#print axioms support_body
#print axioms block_forces
#print axioms block_from_body
#print axioms block_extends

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
