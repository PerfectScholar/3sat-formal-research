import ResidualScopeAffineMix

/-! Compile each odd row mixture to a shared XOR system, with private coefficients. -/
namespace CanonicalResidual.ScopeAffineSamples

open Cslib.Logic.PL Cslib.Complexity
open ScopeConsistency (Tables Word)
open SameScopeTrim (Table value)

def visible (v : Nat) : Nat := 2*v

def coefficient (i j : Nat) : Nat := 2*Nat.pair i j + 1

def equationAt (t : Table) (i v : Nat) : AffineEquation Nat :=
  ⟨visible v :: (positions t (fun w => value t.1 w v)).map (coefficient i),false⟩

def block (t : Table) (i : Nat) : XORSAT.System :=
  ⟨(positions t (fun _ => true)).map (coefficient i),true⟩ :: t.1.map (equationAt t i)

private theorem xor_zero (a b : Bool) : a+b = false ↔ b = a := by cases a <;> cases b <;> decide

theorem block_exact (t : Table) (i : Nat) (a : Nat → Bool) : (block t i).Holds a ↔
    weight t (fun _ => true) (a ∘ coefficient i) = true ∧
      ∀ v ∈ t.1, weight t (fun w => value t.1 w v) (a ∘ coefficient i) = a (visible v) := by
  simp only [AffineSystem.Holds,block,List.forall_mem_cons,List.forall_mem_map,AffineEquation.Holds,
    equationAt,List.map_cons,List.sum_cons,List.map_map,xor_zero,weight]

def board (ts : Tables) : XORSAT.System := ts.zipIdx.flatMap fun (t,i) => block t i

theorem board_exact (ts : Tables) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (board ts).Holds b ∧ ∀ v, b (visible v) = a v) ↔
      ∀ t ∈ ts, AffineReads t a := by
  constructor
  · rintro ⟨b,model,original⟩ t used
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp used
    have local_ : (block t i).Holds b := fun e he =>
      model e (List.mem_flatMap.mpr ⟨(t,i),List.mk_mem_zipIdx_iff_getElem?.mpr index,he⟩)
    have ⟨odd,bits⟩ := (block_exact t i b).mp local_
    exact ⟨_,odd,fun v hv => (bits v hv).trans (original v)⟩
  · intro all
    have atIndex (i : Nat) : ∃ c : Nat → Bool, ∀ t, ts[i]? = some t →
        weight t (fun _ => true) c = true ∧ ∀ v ∈ t.1, weight t (fun w => value t.1 w v) c = a v := by
      cases h : ts[i]? with
      | none => exact ⟨fun _ => false,by simp⟩
      | some t =>
        obtain ⟨c,odd,bits⟩ := all t (List.mem_of_getElem? h)
        exact ⟨c,fun _ eq => Option.some.inj eq ▸ ⟨odd,bits⟩⟩
    choose coeff accepted using atIndex
    let b (v : Nat) := if v % 2 = 0 then a (v / 2) else
      let p := Nat.unpair (v / 2)
      coeff p.1 p.2
    have originals (v : Nat) : b (visible v) = a v := by
      simp [b,visible,show 2*v % 2 = 0 by omega,show 2*v / 2 = v by omega]
    have weights (i j : Nat) : b (coefficient i j) = coeff i j := by
      have code : (2*Nat.pair i j+1)/2 = Nat.pair i j := by omega
      simp [b,coefficient,code,Nat.unpair_pair]
    refine ⟨b,?_,originals⟩
    intro e used
    obtain ⟨⟨t,i⟩,idx,loc⟩ := List.mem_flatMap.mp used
    have agree : b ∘ coefficient i = coeff i := funext (weights i)
    have props := accepted i t (List.mk_mem_zipIdx_iff_getElem?.mp idx)
    have local_ : (block t i).Holds b := (block_exact ..).mpr
      ⟨by rw [agree]; exact props.1,fun v hv => by rw [agree,originals]; exact props.2 v hv⟩
    exact local_ e loc

def tailSamples (ts : Tables) (p : Table × Nat) : Tables := (ts.drop (p.2+1)).map (sample p.1)

def pairSamples (ts : Tables) : Tables := ts ++ ts.zipIdx.flatMap (tailSamples ts)

theorem pairSamples_hull (ts : Tables) (a : Nat → Bool) :
    (∀ t ∈ pairSamples ts, AffineReads t a) ↔ ∀ t ∈ ScopePairLift.lift ts, AffineReads t a := by
  simp only [pairSamples,ScopePairLift.lift,List.forall_mem_append,List.forall_mem_flatMap,
    tailSamples,ScopePairLift.tailJoins,List.forall_mem_map,sampled_hull_exact]

theorem board_joint_hull (ts : Tables) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (board (pairSamples ts)).Holds b ∧ ∀ v, b (visible v) = a v) ↔
      ∀ t ∈ ScopePairLift.lift ts, AffineReads t a :=
  (board_exact ..).trans (pairSamples_hull ..)

theorem reads_affine {t : Table} {a : Nat → Bool} (model : ScopeConsistency.Reads t a) : AffineReads t a := by
  obtain ⟨w,hw,same⟩ := model
  exact (affineReads_congr same).mp (row_affine hw)

def refutes (ts : Tables) : Bool := !XORSAT.solve (board (pairSamples ts))

theorem refutes_sound {ts : Tables} (hit : refutes ts = true) (a : Nat → Bool) : ¬ ScopeConsistency.Models ts a := by
  intro model
  have all := (ScopePairLift.lift_models ts a).mpr model
  obtain ⟨b,holds,_⟩ := (board_joint_hull ts a).mpr (fun t ht => reads_affine (all t ht))
  have accepted := (XORSAT.solve_eq_true_iff _).mpr ⟨b,holds⟩
  simp [refutes,accepted] at hit

end CanonicalResidual.ScopeAffineSamples
