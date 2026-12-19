import ResidualPhaseRelativeBorderPortChainOverlapClosureNative
import ResidualPhaseRelativeBorderPortChainBlindTriplesNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

inductive Site
  | clause (row : Nat)
  | gate (port edge : Nat) (right : Bool)
deriving DecidableEq

def litAt (f : CNF Nat) (i j : Nat) : Literal Nat :=
  (f.getD i []).getD j (0,false)

def hub (v : Nat) : Nat := 4*v

def point (p j : Nat) : Nat := 4*Nat.pair p j+1

def helper (p j : Nat) (right : Bool) : Nat :=
  4*Nat.pair p j+(if right then 3 else 2)

def owner (f : CNF Nat) (p : Nat) : Nat := (litAt f (p/3) (p%3)).1

def sign (f : CNF Nat) (p : Nat) : Bool := (litAt f (p/3) (p%3)).2

def node (f : CNF Nat) (p j : Nat) : Nat := if j=0 then hub (owner f p) else point p j

def occurrence (k : Nat) (f : CNF Nat) (i j : Nat) : Literal Nat :=
  (point (3*i+j) (k+1),(litAt f i j).2)

def clauseAt (k : Nat) (f : CNF Nat) (i : Nat) : Clause Nat :=
  (List.range 3).map (occurrence k f i)

def orRows : List (List Bool) :=
  [[false,false,false],[true,false,true],[true,true,false],[true,true,true]]

def orTable (out lo hi : Nat) : Constraint Table Nat := ⟨⟨3,orRows⟩,[out,lo,hi]⟩

def tableAt (k : Nat) (f : CNF Nat) : Site → Constraint Table Nat
  | .clause i => BlindTriples.tableOf (clauseAt k f i)
  | .gate p e right => orTable (node f p (e+(if right then 1 else 0))) (helper p e false) (helper p e true)

def sites (k size : Nat) : List Site :=
  ((List.range size).map Site.clause) ++
    (List.range (3*size)).flatMap (fun p =>
      (List.range (k+1)).flatMap (fun e => [.gate p e false,.gate p e true]))

def encode (k : Nat) (f : CNF Nat) : Tables := (sites k f.length).map (tableAt k f)

theorem clause_site {k size i : Nat} (hi : i<size) : Site.clause i∈sites k size :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi))

theorem gate_site {k size p e : Nat} (hp : p<3*size) (he : e≤k) (right : Bool) :
    Site.gate p e right∈sites k size :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,List.mem_range.mpr hp,
    List.mem_flatMap.mpr ⟨e,List.mem_range.mpr (by omega),by cases right <;> simp⟩⟩)

theorem site_spec {k size : Nat} {site : Site} (used : site∈sites k size) :
    match site with
    | .clause i => i<size
    | .gate p e _ => p<3*size ∧ e≤k := by
  rcases List.mem_append.mp used with hc | hg
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mp hi
  · obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp hg
    obtain ⟨e,he,atSite⟩ := List.mem_flatMap.mp inside
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atSite
    rcases atSite with rfl | rfl <;> exact ⟨List.mem_range.mp hp,by have := List.mem_range.mp he; omega⟩

theorem or_eval (a : Nat → Bool) (out lo hi : Nat) :
    (orTable out lo hi).eval Table.sem a=true ↔ a out=(a lo || a hi) := by
  rw [Constraint.eval,Table.sem_eq_true]
  have formed : (orTable out lo hi).rel.wellFormed=true := by
    change (⟨3,orRows⟩ : Table).wellFormed=true
    decide
  rw [and_iff_right formed]
  change [a out,a lo,a hi]∈orRows ↔ _
  cases a out <;> cases a lo <;> cases a hi <;> decide

theorem or_row {w : List Bool} (used : w∈orRows) :
    ∃ b x y, w=[b,x,y] ∧ b=(x||y) := by
  simp only [orRows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> exact ⟨_,_,_,rfl,rfl⟩

structure Values where
  base : Nat → Bool
  path : Nat → Nat → Bool
  aux : Nat → Nat → Bool → Bool

def Values.assignment (a : Values) (v : Nat) : Bool :=
  let key := Nat.unpair (v/4)
  match v%4 with
  | 0 => a.base (v/4)
  | 1 => a.path key.1 key.2
  | 2 => a.aux key.1 key.2 false
  | _ => a.aux key.1 key.2 true

@[simp] theorem assignment_hub (a : Values) (v : Nat) : a.assignment (hub v)=a.base v := by
  have mod : (4*v)%4=0 := by omega
  have div : (4*v)/4=v := by omega
  simp [Values.assignment,hub,mod,div]

@[simp] theorem assignment_point (a : Values) (p j : Nat) : a.assignment (point p j)=a.path p j := by
  have mod : (4*Nat.pair p j+1)%4=1 := by omega
  have div : (4*Nat.pair p j+1)/4=Nat.pair p j := by omega
  simp [Values.assignment,point,mod,div,Nat.unpair_pair]

@[simp] theorem assignment_helper (a : Values) (p j : Nat) (right : Bool) :
    a.assignment (helper p j right)=a.aux p j right := by
  cases right
  · have mod : (4*Nat.pair p j+2)%4=2 := by omega
    have div : (4*Nat.pair p j+2)/4=Nat.pair p j := by omega
    simp [Values.assignment,helper,mod,div,Nat.unpair_pair]
  · have mod : (4*Nat.pair p j+3)%4=3 := by omega
    have div : (4*Nat.pair p j+3)/4=Nat.pair p j := by omega
    simp [Values.assignment,helper,mod,div,Nat.unpair_pair]

private theorem key_div (i j : Nat) (small : j<3) : (3*i+j)/3=i := by omega

private theorem key_mod (i j : Nat) (small : j<3) : (3*i+j)%3=j := by omega

@[simp] theorem owner_slot (f : CNF Nat) (i j : Nat) (small : j<3) :
    owner f (3*i+j)=(litAt f i j).1 := by simp [owner,key_div i j small,key_mod i j small]

@[simp] theorem sign_slot (f : CNF Nat) (i j : Nat) (small : j<3) :
    sign f (3*i+j)=(litAt f i j).2 := by simp [sign,key_div i j small,key_mod i j small]

theorem source_clause {f : CNF Nat} (valid : f.IsExactThreeDistinct) {i : Nat} (hi : i<f.length) :
    (List.range 3).map (litAt f i)=f[i] := by
  have width := (valid f[i] (List.getElem_mem hi)).1
  apply List.ext_getElem
  · simp [width]
  intro j hj hr
  simp only [List.getElem_map,List.getElem_range,litAt]
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hr]

theorem clause_scope (k : Nat) (f : CNF Nat) (i : Nat) :
    (tableAt k f (.clause i)).scope=[point (3*i) (k+1),point (3*i+1) (k+1),point (3*i+2) (k+1)] :=
  rfl

theorem occurrence_eval (a : Nat → Bool) (k : Nat) (f : CNF Nat) (i : Nat) :
    (tableAt k f (.clause i)).eval Table.sem a=true ↔
      ∃ j, j<3 ∧ a (point (3*i+j) (k+1))=(litAt f i j).2 := by
  change (BlindTriples.tableOf (clauseAt k f i)).eval Table.sem a=true ↔ _
  rw [BlindTriples.table_eval (by simp [clauseAt]),Clause.eval_eq_true_iff]
  simp [clauseAt,occurrence,List.mem_map]

theorem gate_eval (a : Nat → Bool) (k : Nat) (f : CNF Nat) (p e : Nat) (right : Bool) :
    (tableAt k f (.gate p e right)).eval Table.sem a=true ↔
      a (node f p (e+(if right then 1 else 0)))=(a (helper p e false) || a (helper p e true)) :=
  or_eval ..

theorem encode_exact {f : CNF Nat} (valid : f.IsExactThreeDistinct) (k : Nat) :
    (encode k f).Satisfiable Table.sem ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,all⟩
    have models (s : Site) (hs : s∈sites k f.length) : (tableAt k f s).eval Table.sem a=true :=
      List.all_eq_true.mp all _ (List.mem_map_of_mem hs)
    have wire (p : Nat) (hp : p<3*f.length) (j : Nat) (hj : j≤k+1) :
        a (node f p j)=a (hub (owner f p)) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have edge : j≤k := by omega
        have l := (gate_eval a k f p j false).mp (models _ (gate_site hp edge false))
        have r := (gate_eval a k f p j true).mp (models _ (gate_site hp edge true))
        exact r.trans (l.symm.trans (ih (by omega)))
    refine ⟨fun v => a (hub v),(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro row hr
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
    subst row
    obtain ⟨j,hj,yes⟩ := (occurrence_eval a k f i).mp (models _ (clause_site hi))
    rw [← source_clause valid hi,Clause.eval_eq_true_iff]
    refine ⟨litAt f i j,List.mem_map_of_mem (List.mem_range.mpr hj),?_⟩
    have carried := wire (3*i+j) (by omega) (k+1) le_rfl
    simpa [node,owner_slot f i j hj] using carried.symm.trans yes
  · rintro ⟨a,all⟩
    let state : Values := ⟨a,fun p _ => a (owner f p),fun p _ right => if right then false else a (owner f p)⟩
    refine ⟨state.assignment,List.all_eq_true.mpr ?_⟩
    intro c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    cases s with
    | clause i =>
      have hi := site_spec hs
      have yes := (CNF.eval_eq_true_iff ..).mp all f[i] (List.getElem_mem hi)
      rw [← source_clause valid hi,Clause.eval_eq_true_iff] at yes
      obtain ⟨l,hl,h⟩ := yes
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
      have small := List.mem_range.mp hj
      exact (occurrence_eval _ k f i).mpr ⟨j,small,by simpa [state,owner_slot f i j small] using h⟩
    | gate p e right =>
      apply (gate_eval _ k f p e right).mpr
      have value (j : Nat) : state.assignment (node f p j)=a (owner f p) := by
        unfold node
        split <;> simp only [assignment_hub,assignment_point,state]
      rw [value]
      simp [state]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.LocalWires
