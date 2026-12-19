import ResidualPhaseRelativeBorderPortChainMixedClosureNative
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BlindTriples

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open MixedClosure (byBinary byAffine close inspect)

def omitWord (names : List Nat) (removed : List Bool) : Constraint Table Nat :=
  ⟨⟨3,(bitWords 3).filter (· != removed)⟩,names⟩

def IsOmission (c : Constraint Table Nat) : Prop :=
  ∃ ns w, ns.length=3 ∧ ns.Nodup ∧ w.length=3 ∧ c=omitWord ns w

private theorem triple {A : Type} {xs : List A} (len : xs.length=3) : ∃ a b c, xs=[a,b,c] := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · omega
  · omega
  · omega
  have nil : tail=[] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨a,b,c,by rw [nil]⟩

private def tautAt (v : Nat) : CNF Nat := [[(v,true),(v,false)],[(v,false),(v,true)]]

set_option maxHeartbeats 1300000 in
private theorem local_checks (x y z : Nat) (a b c : Bool) :
    let t := omitWord [x,y,z] [a,b,c]
    BinaryExact.exactTable t=false ∧ AffineFrame.recognizes t=false ∧
      ProjectedPins.localShadow t=tautAt x++tautAt y++tautAt z ∧
      AffineFrame.block t=[⟨[],false⟩] := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1800000 in
theorem normalize_omission {c : Constraint Table Nat} (shape : IsOmission c) :
    Support.reduce c=c := by
  obtain ⟨ns,w,arity,_,width,rfl⟩ := shape
  obtain ⟨x,y,z,rfl⟩ := triple arity
  obtain ⟨i,j,k,rfl⟩ := triple width
  have checked : Support.choose (omitWord [x,y,z] [i,j,k])=[true,true,true] := by
    change Support.choose (omitWord [0,1,2] [i,j,k])=[true,true,true]
    cases i <;> cases j <;> cases k <;> decide
  rw [Support.reduce,checked]
  cases i <;> cases j <;> cases k <;> rfl

theorem omission_formed {c : Constraint Table Nat} (shape : IsOmission c) :
    c.rel.wellFormed=true ∧ c.rel.arity=c.scope.length ∧ c.scope.Nodup := by
  obtain ⟨ns,w,len,distinct,_,rfl⟩ := shape
  refine ⟨Table.wellFormed_eq_true.mpr ?_,len.symm,distinct⟩
  intro r hr
  exact (mem_bitWords ..).mp (List.mem_filter.mp hr).1

private theorem omission_checks {c : Constraint Table Nat} (shape : IsOmission c) :
    BinaryExact.exactTable c=false ∧ AffineFrame.recognizes c=false ∧
      (∀ a, (ProjectedPins.localShadow c).eval a=true) ∧ AffineFrame.block c=[⟨[],false⟩] := by
  obtain ⟨ns,w,arity,_,width,rfl⟩ := shape
  obtain ⟨x,y,z,rfl⟩ := triple arity
  obtain ⟨i,j,k,rfl⟩ := triple width
  obtain ⟨bin,aff,shadow,laws⟩ := local_checks x y z i j k
  refine ⟨bin,aff,fun a => ?_,laws⟩
  have taut (v : Nat) : (tautAt v).eval a=true := by
    cases h : a v <;> simp [tautAt,Clause.eval_cons,h]
  simp only [shadow,CNF.eval_append,taut,Bool.and_self]

theorem full_binary_models {f : Tables} (shape : ∀ c∈f, IsOmission c) (a : Nat → Bool) :
    (ProjectedPins.shadow f).eval a=true :=
  (CNF.eval_flatMap_eq_true_iff ..).mpr (fun c hc => (omission_checks (shape c hc)).2.2.1 a)

theorem full_affine_models {f : Tables} (shape : ∀ c∈f, IsOmission c) (a : Nat → Bool) :
    (AffineFrame.board f).Holds a := by
  intro e used
  obtain ⟨c,hc,inside⟩ := List.mem_flatMap.mp used
  rw [(omission_checks (shape c hc)).2.2.2] at inside
  obtain rfl := List.mem_singleton.mp inside
  rfl

theorem read_word {ns : List Nat} (distinct : ns.Nodup) {w : List Bool} (same : w.length=ns.length) :
    ns.map (SAT.assignment (nameFormula ns) w)=w := by
  apply List.ext_getElem
  · simpa using same.symm
  intro i hi hw
  have bound : i<ns.length := by simpa only [List.length_map] using hi
  simp only [List.getElem_map,SAT.assignment,nameFormula_vars,distinct.idxOf_getElem i bound]
  exact List.getD_eq_getElem _ _ hw

private theorem word_pins {ns : List Nat} (distinct : ns.Nodup) {w : List Bool} (same : w.length=ns.length) :
    ∃ a : Nat → Bool, ∀ l∈ns.zip w, a l.1=l.2 := by
  let a := SAT.assignment (nameFormula ns) w
  have formed := read_word distinct same
  have zipMap (xs : List Nat) : xs.zip (xs.map a)=xs.map (fun v => (v,a v)) := by
    induction xs with
    | nil => rfl
    | cons _ tail ih => simp [ih]
  refine ⟨a,fun l hl => ?_⟩
  rw [← formed,zipMap] at hl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rfl

private theorem realization {f : Tables} (shape : ∀ c∈f, IsOmission c) {c : Constraint Table Nat} (hc : c∈f)
    {w : List Bool} (used : w∈c.rel.rows) : ∃ a : Nat → Bool, ∀ l∈c.scope.zip w, a l.1=l.2 := by
  have ⟨formed,len,different⟩ := omission_formed (shape c hc)
  exact word_pins different ((Table.wellFormed_eq_true.mp formed w used).trans len)

private theorem map_if_all_rows {f : Tables} {p : Constraint Table Nat → List Bool → Bool}
    (each : ∀ c∈f, ∀ w∈c.rel.rows, p c w=true) :
    f.map (fun c => (⟨⟨c.rel.arity,c.rel.rows.filter (p c)⟩,c.scope⟩ : Constraint Table Nat))=f := by
  have eq : (f.map id : Tables)=f := List.map_id _
  refine (List.map_congr_left ?_).trans eq
  intro c hc
  have keep := List.filter_eq_self.mpr (each c hc)
  rw [keep]
  cases c with
  | mk rel names => cases rel; rfl

theorem common_fixed {f : Tables} (shape : ∀ c∈f, IsOmission c) : byBinary f=f ∧ byAffine f=f := by
  constructor
  · apply map_if_all_rows
    intro c hc w hw
    obtain ⟨a,pins⟩ := realization shape hc hw
    exact (ProjectedPins.viable_exact (ProjectedPins.shadow_binary f) _).mpr
      ⟨a,full_binary_models shape a,pins⟩
  · apply map_if_all_rows
    intro c hc w hw
    obtain ⟨a,pins⟩ := realization shape hc hw
    exact (AffineFrame.viable_exact _ _).mpr ⟨a,full_affine_models shape a,pins⟩

theorem close_identity {f : Tables} (shape : ∀ c∈f, IsOmission c) : close f=f := by
  unfold close
  rw [Function.iterate_fixed ((MixedClosure.step_fixed_iff _).mpr (common_fixed shape))]

theorem screens_decline {f : Tables} (shape : ∀ c∈f, IsOmission c) (nonempty : f≠[]) :
    inspect (close f)=none := by
  rw [close_identity shape]
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
  have ⟨bin,aff,_,_⟩ := omission_checks (shape c hc)
  have binNo : BinaryExact.ready f=false := Bool.eq_false_iff.mpr (fun yes =>
    Bool.false_ne_true (bin.symm.trans (List.all_eq_true.mp yes c hc)))
  have affNo : AffineFrame.ready f=false := Bool.eq_false_iff.mpr (fun yes =>
    Bool.false_ne_true (aff.symm.trans (List.all_eq_true.mp yes c hc)))
  have rows : hasEmpty f=false := by
    apply Bool.eq_false_iff.mpr
    intro empty
    obtain ⟨t,ht,none⟩ := List.any_eq_true.mp empty
    obtain ⟨ns,w,_,_,len,rfl⟩ := shape t ht
    obtain ⟨x,y,z,rfl⟩ := triple len
    cases x <;> cases y <;> cases z <;> contradiction
  have models := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨ProjectedPins.shadow_binary f,fun _ => false,full_binary_models shape _⟩
  have xorModels := (XORSAT.solve_eq_true_iff _).mpr ⟨fun _ => false,full_affine_models shape _⟩
  simp [inspect,BinaryExact.direct,AffineFrame.screen,models,xorModels,rows,binNo,affNo]

def tableOf (r : Clause Nat) : Constraint Table Nat := omitWord (r.map Prod.fst) (r.map (fun p => !p.2))

def encode (f : CNF Nat) : Tables := f.map tableOf

theorem table_shape {r : Clause Nat} (valid : r.IsExactThreeDistinct) : IsOmission (tableOf r) := by
  obtain ⟨a,b,c,rfl,different⟩ := Clause.isExactThreeDistinct_iff.mp valid
  exact ⟨_,_,rfl,by simpa [and_assoc] using different,rfl,rfl⟩

theorem table_eval {r : Clause Nat} (small : r.length=3) (a : Nat → Bool) :
    (tableOf r).eval Table.sem a=true ↔ r.eval a=true := by
  have formed : (tableOf r).rel.wellFormed=true := Table.wellFormed_eq_true.mpr fun w hw =>
    (mem_bitWords ..).mp (List.mem_filter.mp hw).1
  have len : (((tableOf r).scope).map a).length=3 := by simp [tableOf,omitWord,small]
  unfold Constraint.eval
  rw [Table.sem_eq_true,and_iff_right formed]
  change (tableOf r).scope.map a∈(bitWords 3).filter (· != r.map (fun p => !p.2)) ↔ _
  rw [List.mem_filter,and_iff_right ((mem_bitWords ..).mpr len)]
  obtain ⟨p,q,s,rfl⟩ := triple small
  obtain ⟨x,b0⟩ := p
  obtain ⟨y,b1⟩ := q
  obtain ⟨z,b2⟩ := s
  cases b0 <;> cases b1 <;> cases b2 <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [tableOf,omitWord,Clause.eval_cons,hx,hy,hz]

theorem encode_exact {f : CNF Nat} (valid : f.IsExactThreeDistinct) (a : Nat → Bool) :
    (encode f).eval Table.sem a=true ↔ f.eval a=true := by
  simp only [encode,CSP.eval,List.all_eq_true,List.forall_mem_map,CNF.eval_eq_true_iff]
  exact forall₂_congr fun r hr => table_eval (valid r hr).1 a

theorem encode_fixed {f : CNF Nat} (valid : f.IsExactThreeDistinct) : close (encode f)=encode f :=
  close_identity (fun c hc => by obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc; exact table_shape (valid r hr))

theorem encode_blind {f : CNF Nat} (valid : f.IsExactThreeDistinct) (nonempty : f≠[]) :
    inspect (close (encode f))=none :=
  screens_decline (fun c hc => by obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc; exact table_shape (valid r hr))
    (by simpa [encode] using nonempty)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BlindTriples
