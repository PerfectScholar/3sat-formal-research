import ResidualAffinePhaseTransfer

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseLearning (pin)
open AffineRows (Equations)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope Word row permits scopeList width_exact)

def port : Scope := (0,1,2)

def primary : Query := ([],[row port (false,false,false),row port (true,true,false),
  row port (true,true,true),row port (true,true,true)])

def changed : Query := ([],[row port (false,false,false),row port (true,true,false),
  row port (true,true,true),row port (true,false,true)])

theorem same_support : primary.2.map (List.map Prod.fst) = changed.2.map (List.map Prod.fst) := rfl

def primaryLocal : Local := condition (Orbit.pad primary.2) (0,true) port

def changedLocal : Local := condition (Orbit.pad changed.2) (0,true) port

theorem primary_masks (d : Word) : allowed primaryLocal d = (d.1 && d.2.1) := by
  obtain ⟨a,b,c⟩ := d
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem changed_masks (d : Word) : allowed changedLocal d = (d.1 && (d.2.1 || d.2.2)) := by
  obtain ⟨a,b,c⟩ := d
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem primary_affine : affine primaryLocal = true := by
  apply (affine_iff_representable _).mpr
  refine ⟨[((true,false,false),true),((false,true,false),true)],?_⟩
  intro d
  rw [primary_masks]
  obtain ⟨a,b,c⟩ := d
  cases a <;> cases b <;> cases c <;> decide

theorem changed_nonaffine : affine changedLocal = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have one : allowed changedLocal (true,true,true) = true := by rw [changed_masks]; rfl
  have two : allowed changedLocal (true,true,false) = true := by rw [changed_masks]; rfl
  have three : allowed changedLocal (true,false,true) = true := by rw [changed_masks]; rfl
  have bad := affine_xor_three h one two three
  change allowed changedLocal (true,false,false) = true at bad
  rw [changed_masks] at bad
  exact Bool.false_ne_true bad

theorem changed_transfer_exists : ∃ d, allowed changedLocal d = true :=
  ⟨(true,true,false),by rw [changed_masks]; rfl⟩

theorem changed_no_affine_projection (F : Equations) (s : Scope) :
    ¬ ∀ w : Word, (∃ a : Nat → Bool, F.Holds a ∧
      BinaryTorsoPath.TwoCut.ScopedFlips.restrict s a = w) ↔ allowed changedLocal w = true := by
  intro view
  have one := (view (true,true,true)).mpr (by rw [changed_masks]; rfl)
  have two := (view (true,true,false)).mpr (by rw [changed_masks]; rfl)
  have three := (view (true,false,true)).mpr (by rw [changed_masks]; rfl)
  have bad := (view (true,false,false)).mp (projected_xor_three one two three)
  rw [changed_masks] at bad
  exact Bool.false_ne_true bad

private theorem primary_scopes : scopeList (Orbit.pad primary.2) = [port] := rfl

private theorem changed_scopes : scopeList (Orbit.pad changed.2) = [port] := rfl

theorem changed_genuine_transfer (a : Nat → Bool) (gate : a 0 = true) (yes : changed.2.eval a = true) :
    let d : Nat → Bool := fun n => n == 0 || n == 1
    FlipNormalization.xor a d 0 = false ∧ changed.2.eval (FlipNormalization.xor a d) = true := by
  dsimp only
  let d : Nat → Bool := fun n => n == 0 || n == 1
  have kernel : (Orbit.kernel changed.1).Holds d := by simp [Orbit.kernel,changed,AffineSystem.Holds]
  have board : changed.1.Holds a := by simp [changed,AffineSystem.Holds]
  have conditions : ∀ s ∈ scopeList (Orbit.pad changed.2),
      allowed (condition (Orbit.pad changed.2) (0,true) s)
        (BinaryTorsoPath.TwoCut.ScopedFlips.restrict s d) = true := by
    intro s used
    rw [changed_scopes] at used
    rw [List.mem_singleton.mp used]
    exact (changed_masks _).trans rfl
  have result := transport_mask (q := changed) (v := 0) (b := true) (d := d)
    ((width_exact _).mp (by decide +kernel)) rfl kernel conditions board yes gate
  exact ⟨((pinState_holds ..).mp result.1).1,result.2⟩

theorem primary_detects : detects (primary,(0,true)) = true := by
  let d : Nat → Bool := fun n => n == 0 || n == 1
  refine (detects_exact _).mpr ⟨(width_exact _).mp (by decide +kernel),d,rfl,?_ ,?_⟩
  · simp [Orbit.kernel,primary,AffineSystem.Holds]
  · intro s used
    rw [primary_scopes] at used
    rw [List.mem_singleton.mp used]
    exact ⟨primary_affine,(primary_masks _).trans rfl⟩

theorem primary_no_reverse (d : Word) :
    allowed (condition (Orbit.pad primary.2) (0,false) port) d = false := by
  obtain ⟨a,b,c⟩ := d
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem primary_reverse_declines : detects (primary,(0,false)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,d,_,_,tables⟩ := (detects_exact _).mp yes
  have permits := (tables port (by rw [primary_scopes]; simp)).2
  rw [primary_no_reverse] at permits
  exact Bool.false_ne_true permits

theorem old_cannot_flip_pivot : ¬ ∃ d : Nat → Bool, (Orbit.periods primary).Holds d ∧ d 0 = true := by
  rintro ⟨d,holds,gate⟩
  have sub := ((AffineTriangularPivots.append_holds _ _ d).mp holds).2
  have verified := (BinaryTorsoPath.TwoCut.ScopedFlips.compile_exact _ d).mp sub port (by rw [primary_scopes]; simp)
  have noFlip (m : Word) : permits (BinaryTorsoPath.TwoCut.ScopedFlips.tableAt (Orbit.pad primary.2) port) m = true →
      m.1 = false := by
    obtain ⟨a,b,c⟩ := m
    cases a <;> cases b <;> cases c <;> decide +kernel
  exact Bool.false_ne_true ((noFlip _ verified).symm.trans gate)

theorem changed_declines : detects (changed,(0,true)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,d,_,_,tables⟩ := (detects_exact _).mp yes
  have localVerified : affine changedLocal = true := (tables port (by rw [changed_scopes]; simp)).1
  exact Bool.false_ne_true (changed_nonaffine.symm.trans localVerified)

theorem cut_adds_pin : cutBoard (catalog (Orbit.pad primary.2)) primary.1 (0,true) = [pin (0,false)] := by
  have test : XORSAT.solve (maskSystem (catalog (Orbit.pad primary.2)) primary.1 (0,true)) = true :=
    (Bool.and_eq_true_iff.mp primary_detects).2
  simp only [cutBoard,test,ite_true]
  rfl

theorem primary_sweep_pins : pin (0,false) ∈ (reduce primary).1 := by
  let rest : List (Nat × Bool) := [(1,false),(1,true),(2,false),(2,true)]
  let tables := catalog (Orbit.pad primary.2)
  have order : choices primary = (0,false) :: (0,true) :: rest := by decide +kernel
  have shape : BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad primary.2) = true :=
    (Bool.and_eq_true_iff.mp primary_detects).1
  have no : XORSAT.solve (maskSystem tables primary.1 (0,false)) = false := by
    have old := primary_reverse_declines
    simp only [detects,shape,Bool.true_and] at old
    exact old
  have first : cutBoard tables primary.1 (0,false) = primary.1 := by simp [cutBoard,no]
  change pin (0,false) ∈ (if BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad primary.2) then
      ((choices primary).foldl (cutBoard tables) primary.1,primary.2) else primary).1
  simp only [shape,ite_true,order,List.foldl_cons,first]
  have after : cutBoard tables primary.1 (0,true) = [pin (0,false)] := cut_adds_pin
  rw [after]
  exact sweep_keeps tables _ rest List.mem_cons_self

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Controls
