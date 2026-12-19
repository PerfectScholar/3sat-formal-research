import ResidualPairEraseSemanticHardnessNative
import ResidualSinglePairPivot

/-! Contract an indexed guarded pair through its private wire. The remaining
source can be an arbitrary exact 3-CNF. -/
namespace CanonicalResidual.SinglePivotSemantic

open Cslib.Logic.PL Cslib.Complexity
open PairEraseSemantic (guarded pack home wire lift read guarded_at_zero)

set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

def gate : Literal Nat := (2,true)

def incident : CNF Nat := [[(0,true),gate],[(0,false),gate]]

def wrap (f : CNF Nat) : CNF Nat := incident ++ guarded f

def eraseAtZero (f : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, (BoundedPivot.outsideRows (f,0)).eval a = true →
    ∃ bit : Bool, f.eval (Function.update a 0 bit) = true

def unlift (l : Literal Nat) : Literal Nat := ((l.1-4)/2,l.2)

def slot (g : CNF Nat) (i : Nat) : Clause Nat :=
  let l := g.getD (2*i) []
  let r := g.getD (2*i+1) []
  [unlift (read l 1),unlift (read r 1),unlift (read r 2)]

def candidate (g : CNF Nat) : CNF Nat := (List.range (g.length/2)).map (slot g)

def recover (g : CNF Nat) : Option (CNF Nat) :=
  let f := candidate g
  if EUThreeSAT.syntaxCheck f && guarded f == g then some f else none

private theorem pack_length (p : Clause Nat × Nat) : (pack p).length = 2 := rfl

private theorem pack_flat_length (ps : List (Clause Nat × Nat)) :
    (ps.flatMap pack).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons,List.length_append,pack_length,ih]; simp [Nat.mul_succ,Nat.add_comm]

private theorem pack_at (ps : List (Clause Nat × Nat)) {i : Nat} (bound : i < ps.length) :
    (ps.flatMap pack).getD (2*i) [] = (pack ps[i]).getD 0 [] ∧
      (ps.flatMap pack).getD (2*i+1) [] = (pack ps[i]).getD 1 [] := by
  induction ps generalizing i with
  | nil => simp at bound
  | cons p ps ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      have inTail : i < ps.length := by simpa using bound
      have a : 2 * (i+1) = 2*i+2 := by omega
      rw [List.flatMap_cons,a]
      change (pack p ++ ps.flatMap pack).getD (2*i+2) [] = (pack ps[i]).getD 0 [] ∧
        (pack p ++ ps.flatMap pack).getD (2*i+2+1) [] = (pack ps[i]).getD 1 []
      have reduce (k : Nat) : (pack p ++ ps.flatMap pack).getD (k+2) [] =
          (ps.flatMap pack).getD k [] := by simp [pack,List.getD]
      rw [reduce,show 2*i+2+1 = (2*i+1)+2 by omega,reduce]
      exact ih inTail

private theorem unlift_lift (l : Literal Nat) : unlift (lift l) = l := by
  rcases l with ⟨v,b⟩
  simp [unlift,lift,home]

theorem guarded_count (f : CNF Nat) : (guarded f).length = 2*f.length := by
  rw [guarded,pack_flat_length,List.length_zipIdx]

theorem candidate_guarded {f : CNF Nat} (well : f.IsExactThreeDistinct) : candidate (guarded f) = f := by
  unfold candidate
  rw [guarded_count,show 2*f.length / 2 = f.length by omega]
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  have listed : i < f.zipIdx.length := by simpa using hj
  have places := pack_at f.zipIdx listed
  have atIndex : f.zipIdx[i] = (f[i],i) := by simp
  change [unlift (read ((guarded f).getD (2*i) []) 1),
    unlift (read ((guarded f).getD (2*i+1) []) 1),
    unlift (read ((guarded f).getD (2*i+1) []) 2)] = f[i]
  rw [guarded,places.1,places.2,atIndex]
  obtain ⟨l,m,n,shape,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (well f[i] (List.getElem_mem hj))
  rw [shape]
  simp [pack,PairEraseSemantic.read,List.getD,unlift_lift]

theorem recover_image {f : CNF Nat} (well : f.IsExactThreeDistinct) : recover (guarded f) = some f := by
  simp [recover,candidate_guarded well,(EUThreeSAT.syntaxCheck_iff _).mpr well]

theorem recover_recognizes {g f : CNF Nat} (hit : recover g = some f) :
    f.IsExactThreeDistinct ∧ guarded f = g := by
  unfold recover at hit
  dsimp only at hit
  split at hit
  · rename_i check
    obtain rfl := Option.some.inj hit
    obtain ⟨width,same⟩ := Bool.and_eq_true_iff.mp check
    exact ⟨(EUThreeSAT.syntaxCheck_iff _).mp width,beq_iff_eq.mp same⟩
  · contradiction

theorem recover_model_exact {g f : CNF Nat} (hit : recover g = some f) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b, b 2 = false ∧ b ∘ home = a ∧ g.eval b = true := by
  obtain ⟨well,rfl⟩ := recover_recognizes hit
  exact (guarded_at_zero well a).symm

theorem recovered_arity {g f : CNF Nat} (hit : recover g = some f) : g.length = 2*f.length := by
  rw [← (recover_recognizes hit).2,guarded_count]

private theorem wire_ne_home (i v : Nat) : wire i ≠ home v := by
  unfold wire home
  omega

theorem private_wire_across_blocks {r row : Clause Nat} {i j : Nat}
    (different : i ≠ j) (used : row ∈ pack (r,j)) (l : Literal Nat) (hit : l ∈ row) :
    l.1 ≠ wire i := by
  have gate_off : 2 ≠ wire i := by unfold wire; omega
  have other_off : wire j ≠ wire i := by unfold wire; omega
  have data_off (k : Nat) : (lift (read r k)).1 ≠ wire i := (wire_ne_home i _).symm
  simp only [pack,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  · rcases hit with rfl | rfl | rfl
    · exact gate_off
    · exact data_off 0
    · exact other_off
  · rcases hit with rfl | rfl | rfl
    · exact other_off
    · exact data_off 1
    · exact data_off 2

theorem private_wire_contraction (l m n : Literal Nat) (i : Nat) :
    let p := ((pack ([l,m,n],i)).restrict 2 false,wire i)
    SinglePairPivot.eligible p = true ∧ BoundedPivot.output p = [[lift l,lift m,lift n].dedup] := by
  have gate_off : wire i ≠ 2 := by unfold wire; omega
  have home_off (v : Nat) : home v ≠ 2 := by unfold home; omega
  have branch_off (v : Nat) : home v ≠ wire i := (wire_ne_home i v).symm
  rcases l with ⟨x,a⟩
  rcases m with ⟨y,b⟩
  rcases n with ⟨z,c⟩
  have away' (v : Nat) : (home v == wire i) = false := beq_eq_false_iff_ne.mpr (branch_off v)
  cases a <;> cases b <;> cases c <;>
    simp [SinglePairPivot.eligible,BoundedPivot.output,BoundedPivot.phase,BoundedPivot.summary,
      BoundedPivot.endpoints,PairProjection.localRows,PairProjection.outsideRows,PairProjection.touches,
      PairProjection.disjoin,CrossingProjection.resolve,CNF.restrict,
      pack,PairEraseSemantic.read,List.getD,lift,gate_off,Ne.symm gate_off,
      home_off,fun v => Ne.symm (home_off v),branch_off,wire_ne_home,away']

private theorem guard_avoids_zero {f : CNF Nat} {r : Clause Nat} (used : r ∈ guarded f) :
    PairProjection.touches (0,0) r = false := by
  obtain ⟨⟨c,i⟩,_,present⟩ := List.mem_flatMap.mp used
  have literal (j : Nat) : ((lift (read c j)).1 == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    change home (read c j).1 ≠ 0
    unfold home
    omega
  have internal : (wire i == 0) = false := by
    apply beq_eq_false_iff_ne.mpr
    unfold wire
    omega
  simp only [pack,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl <;> simp [PairProjection.touches,literal,internal]

theorem outside_wrap (f : CNF Nat) : BoundedPivot.outsideRows (wrap f,0) = guarded f := by
  have keep : (guarded f).filter (fun r => !PairProjection.touches (0,0) r) = guarded f :=
    List.filter_eq_self.mpr (fun _ use => by simp [guard_avoids_zero use])
  change ((incident ++ guarded f).filter (fun r => !PairProjection.touches (0,0) r)) = _
  rw [List.filter_append,keep]
  rfl

theorem local_wrap (f : CNF Nat) : BoundedPivot.localRows (wrap f,0) = incident := by
  have drop : (guarded f).filter (PairProjection.touches (0,0)) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ use => by simp [guard_avoids_zero use])
  change ((incident ++ guarded f).filter (PairProjection.touches (0,0))) = _
  rw [List.filter_append,drop]
  rfl

theorem phase_wrap (f : CNF Nat) (bit : Bool) : BoundedPivot.phase (wrap f,0) bit = [[gate]] := by
  unfold BoundedPivot.phase
  rw [local_wrap]
  cases bit <;> rfl

theorem wrap_width {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    ∀ r ∈ wrap f, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with localRow | exterior
  · simp only [incident,List.mem_cons,List.not_mem_nil,or_false] at localRow
    rcases localRow with rfl | rfl <;> decide
  · have also : r ∈ PairEraseSemantic.raw f := List.mem_append_right _ exterior
    obtain ⟨l,m,n,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (PairEraseSemantic.raw_width well r also)
    simp

theorem wrap_count (f : CNF Nat) : (wrap f).length = 2*f.length+2 := by
  rw [wrap,List.length_append,guarded_count]
  simp [incident,Nat.add_comm]

theorem wrap_known_model (f : CNF Nat) : (wrap f).eval (fun v => v == 2) = true := by
  simp only [wrap,CNF.eval_append,PairEraseSemantic.guarded_sat_when_on]
  rfl

theorem wrap_erase_iff_entails (f : CNF Nat) :
    eraseAtZero (wrap f) ↔ ∀ a : Nat → Bool,(guarded f).eval a = true → a 2 = true := by
  unfold eraseAtZero
  simp only [← BoundedPivot.output_exact (wrap f,0),BoundedPivot.output,outside_wrap,
    CNF.eval_append,Bool.and_eq_true]
  have same : BoundedPivot.summary (wrap f,0) = [[gate]] := by
    rw [BoundedPivot.summary,phase_wrap,phase_wrap]
    rfl
  simp [same,gate,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  constructor
  · intro h a fit
    exact (h a fit).2
  · intro h a fit
    exact ⟨fit,h a fit⟩

theorem wrap_exact {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    eraseAtZero (wrap f) ↔ ¬ f.Satisfiable := by
  rw [wrap_erase_iff_entails]
  constructor
  · rintro forced ⟨a,fit⟩
    obtain ⟨b,denied,_,exterior⟩ := (guarded_at_zero well a).mpr fit
    exact Bool.false_ne_true (denied.symm.trans (forced b exterior))
  · intro dead a exterior
    cases denied : a 2 with
    | true => rfl
    | false =>
      exact (dead ⟨a ∘ home,(guarded_at_zero well (a ∘ home)).mp ⟨a,denied,rfl,exterior⟩⟩).elim

end CanonicalResidual.SinglePivotSemantic

