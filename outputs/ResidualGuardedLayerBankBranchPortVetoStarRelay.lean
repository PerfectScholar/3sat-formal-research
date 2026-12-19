import ResidualGuardedLayerBankBranchPortVetoStarClosure
import ResidualGuardedLayerBankBranchPortVetoPathCollapse

/-! Two disjoint path locks feed a third guard only after the first simultaneous round. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Relay

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardMiddleCut

set_option maxHeartbeats 450000

def x : Literal Nat := (0,true)
def z : Literal Nat := (10,true)
def y : Literal Nat := (20,true)

def lock (offset : Nat) : CNF Nat :=
  (Paths.select 3 (Paths.full 3)).map (fun r => r.map (fun l => (offset+l.1,l.2)))

def join (sign : Bool) : CNF Nat :=
  [[y,(0,false),(21,true)],[y,(10,false),(21,sign)]]

def instanceCNF (sign : Bool) : CNF Nat := lock 0 ++ lock 10 ++ join sign

def first (sign : Bool) : CNF Nat := rounds (setup (instanceCNF sign)) 1
def second (sign : Bool) : CNF Nat := rounds (setup (instanceCNF sign)) 2

private theorem lock_model (o : Nat) (a : Nat → Bool) (h : (lock o).eval a = true) :
    (Paths.select 3 (Paths.full 3)).eval (fun v => a (o+v)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have shifted := (CNF.eval_eq_true_iff ..).mp h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have translate (row : Clause Nat) :
      Clause.eval a (row.map (fun l => (o+l.1,l.2))) = row.eval (fun v => a (o+v)) := by
    induction row with
    | nil => rfl
    | cons l r ih =>
      rw [List.map_cons,Clause.eval_cons,Clause.eval_cons,ih]
      rfl
  exact (translate r) ▸ shifted

theorem lock_forces (o : Nat) (a : Nat → Bool) (h : (lock o).eval a = true) : a o = true := by
  have hgate := (Paths.full_exact (by decide : 0 < 3) (fun v => a (o+v))).mp (lock_model o a h)
  simpa only [Nat.add_zero] using hgate

private theorem width (sign : Bool) : ∀ r ∈ instanceCNF sign, r.length ≤ 3 := by
  have test : StarConsequences.widthCheck (instanceCNF sign) = true := by cases sign <;> decide +kernel
  simpa [StarConsequences.widthCheck,List.all_eq_true] using test

private theorem xGuard (sign : Bool) : x ∈ guards (instanceCNF sign) := by cases sign <;> decide +kernel
private theorem zGuard (sign : Bool) : z ∈ guards (instanceCNF sign) := by cases sign <;> decide +kernel
private theorem yGuard (sign : Bool) : y ∈ guards (instanceCNF sign) := by cases sign <;> decide +kernel
private theorem unit_catalog {f : CNF Nat} {l : Literal Nat} (h : l ∈ guards f) :
    [l] ∈ StarConsequences.catalog f := by
  obtain ⟨r,used,seen⟩ := List.mem_flatten.mp (List.mem_dedup.mp h)
  apply (StarConsequences.catalog_mem f [l]).mpr
  refine ⟨Nat.le_succ 1,?_⟩
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp used).1,l.2,seen⟩)

private theorem inXStar (sign : Bool) : lock 0 ⊆ star (instanceCNF sign) x := by
  have scan : (lock 0).all (fun r => (star (instanceCNF sign) x).contains r) = true := by
    cases sign <;> decide +kernel
  intro r used
  exact List.contains_iff_mem.mp (List.all_eq_true.mp scan _ used)

private theorem inZStar (sign : Bool) : lock 10 ⊆ star (instanceCNF sign) z := by
  have scan : (lock 10).all (fun r => (star (instanceCNF sign) z).contains r) = true := by
    cases sign <;> decide +kernel
  intro r used
  exact List.contains_iff_mem.mp (List.all_eq_true.mp scan _ used)

private theorem model_subset {f g : CNF Nat} (part : g ⊆ f) {a : Nat → Bool}
    (model : f.eval a = true) : g.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (part used))

attribute [local irreducible] grow in
theorem first_learns_gates (sign : Bool) : [x] ∈ first sign ∧ [z] ∈ first sign := by
  have inspect (r : Clause Nat) := grow_mem (k := []) (width sign) (List.nil_subset _) r
  constructor
  · apply (inspect [x]).mpr
    refine ⟨unit_catalog (xGuard sign),Or.inr ⟨x,xGuard sign,Or.inl rfl,?_⟩⟩
    intro a _ localModel
    have bit := lock_forces 0 a (model_subset (inXStar sign) localModel)
    simpa [x,Clause.eval_cons,Clause.eval_nil,Literal.eval] using bit
  · apply (inspect [z]).mpr
    refine ⟨unit_catalog (zGuard sign),Or.inr ⟨z,zGuard sign,Or.inl rfl,?_⟩⟩
    intro a _ localModel
    have bit := lock_forces 10 a (model_subset (inZStar sign) localModel)
    simpa [z,Clause.eval_cons,Clause.eval_nil,Literal.eval] using bit

private theorem core_empty (sign : Bool) : (LocalBinary.start (instanceCNF sign)).1 = [] := by
  cases sign <;> decide +kernel

private theorem yStar (sign : Bool) : star (instanceCNF sign) y = join sign := by
  cases sign <;> decide +kernel

attribute [local irreducible] grow in
theorem first_misses_relay (sign : Bool) : [y] ∉ first sign := by
  intro learned
  have inspect := grow_mem (k := []) (width sign) (List.nil_subset _) [y]
  have hit : [y] ∈ grow (setup (instanceCNF sign)) [] := learned
  rcases (inspect.mp hit).2 with prior | ⟨l,_,anchor,entails⟩
  · exact List.not_mem_nil prior
  · have eq : y = l := by simpa [Anchored] using anchor
    subst l
    have core : ((LocalBinary.start (instanceCNF sign)).1 ++ [] : CNF Nat).eval (fun _ => false) = true := by
      rw [core_empty]
      rfl
    have localModel : (star (instanceCNF sign) y).eval (fun _ => false) = true := by
      rw [yStar]
      cases sign <;> decide +kernel
    have bad := entails (fun _ => false) core localModel
    cases bad

attribute [local irreducible] grow StarConsequences.catalog in
theorem second_learns_relay : [y] ∈ second false := by
  have within : first false ⊆ StarConsequences.catalog (instanceCNF false) :=
    (rounds_sublist (setup (instanceCNF false)) 1).subset
  have changeRound : second false = grow (setup (instanceCNF false)) (first false) :=
    Function.iterate_succ_apply' (grow (setup (instanceCNF false))) 1 []
  rw [changeRound]
  apply (grow_mem (width false) within [y]).mpr
  refine ⟨unit_catalog (yGuard false),Or.inr ⟨y,yGuard false,Or.inl rfl,?_⟩⟩
  intro a frame localModel
  rw [CNF.eval_append,Bool.and_eq_true] at frame
  have learned := frame.2
  have xOn : a 0 = true := by
    simpa [x,Clause.eval_cons,Clause.eval_nil,Literal.eval] using
      (CNF.eval_eq_true_iff ..).mp learned _ (first_learns_gates false).1
  have zOn : a 10 = true := by
    simpa [z,Clause.eval_cons,Clause.eval_nil,Literal.eval] using
      (CNF.eval_eq_true_iff ..).mp learned _ (first_learns_gates false).2
  have left := (CNF.eval_eq_true_iff ..).mp localModel [y,(0,false),(21,true)] (by rw [yStar]; simp [join])
  have right := (CNF.eval_eq_true_iff ..).mp localModel [y,(10,false),(21,false)] (by rw [yStar]; simp [join])
  cases hy : a 20 <;> cases hw : a 21 <;>
    simp_all [y,Clause.eval_cons,Clause.eval_nil,Literal.eval]

def controlModel (v : Nat) : Bool := v == 0 || v == 10 || v == 21

theorem one_sign_control (k : Nat) : [y] ∉ rounds (setup (instanceCNF true)) k := by
  have model : (instanceCNF true).eval controlModel = true := by decide +kernel
  have still := rounds_model (width true) controlModel model k
  intro hit
  have bad := (CNF.eval_eq_true_iff ..).mp still [y] hit
  cases bad

theorem whole_pivot_declines (sign : Bool) : Paths.collapse (instanceCNF sign) = none := by
  have missing : CommonPivot.find (instanceCNF sign) = none := by cases sign <;> decide +kernel
  simp [Paths.collapse,missing]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Relay
