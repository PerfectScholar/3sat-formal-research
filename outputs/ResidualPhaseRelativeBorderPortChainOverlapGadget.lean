import ResidualPhaseRelativeBorderPortChainOverlap

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

def old (v : Nat) : Nat := 2*v

def fresh (i slot : Nat) : Nat := 6*i+2*slot+1

def rename (l : Literal Nat) : Literal Nat := (old l.1,l.2)

def blockOf (i : Nat) (p q r : Literal Nat) : CNF Nat :=
  [[rename p,rename q,(fresh i 0,true)],
   [(fresh i 0,false),rename r,(fresh i 1,true)],
   [(fresh i 0,false),rename r,(fresh i 2,true)],
   [rename r,(fresh i 1,false),(fresh i 2,false)]]

def block (data : Clause Nat × Nat) : CNF Nat :=
  let pad := (0,false)
  blockOf data.2 (data.1.getD 0 pad) (data.1.getD 1 pad) (data.1.getD 2 pad)

def split (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap block

private theorem unpack {r : Clause Nat} (h : r.IsExactThreeDistinct) :
    ∃ p q s, r=[p,q,s] ∧ p.1≠q.1 ∧ p.1≠s.1 ∧ q.1≠s.1 :=
  Clause.isExactThreeDistinct_iff.mp h

@[local simp] private theorem old_eq (x y : Nat) : old x=old y ↔ x=y := by
  unfold old
  omega

@[local simp] private theorem old_ne_fresh (x i k : Nat) : old x≠fresh i k := by
  unfold old fresh
  omega

@[local simp] private theorem fresh_ne_old (i k x : Nat) : fresh i k≠old x :=
  Ne.symm (old_ne_fresh x i k)

@[local simp] private theorem fresh_eq (i k l : Nat) : fresh i k=fresh i l ↔ k=l := by
  unfold fresh
  omega

private theorem fresh_owner {i j k l : Nat} (hk : k<3) (hl : l<3)
    (eq : fresh i k=fresh j l) : i=j := by
  unfold fresh at eq
  omega

private theorem blockOf_shape (i : Nat) {p q r : Literal Nat} (pq : p.1≠q.1) :
    (blockOf i p q r).IsExactThreeDistinct := by
  intro s used
  simp only [blockOf,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;>
    simp [rename,Clause.IsExactThreeDistinct,pq]

theorem split_shape {f : CNF Nat} (valid : f.IsExactThreeDistinct) : (split f).IsExactThreeDistinct := by
  intro r hr
  obtain ⟨⟨s,i⟩,source,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,q,t,rfl,pq,_,_⟩ := unpack (valid s (List.fst_mem_of_mem_zipIdx source))
  exact blockOf_shape i pq r used

private abbrev value (a : Nat → Bool) (l : Literal Nat) := a l.1 == l.2

private theorem clause_bits (a : Nat → Bool) (p q r : Literal Nat) :
    Clause.eval a [p,q,r] = (value a p || value a q || value a r) := by
  simp [Clause.eval_cons,Literal.eval,value,Bool.or_assoc]

private theorem block_bits (a : Nat → Bool) (i : Nat) (p q r : Literal Nat) :
    (blockOf i p q r).eval a =
      let x := value (a ∘ old) p
      let y := value (a ∘ old) q
      let z := value (a ∘ old) r
      let u := a (fresh i 0)
      let v := a (fresh i 1)
      let w := a (fresh i 2)
      (x || y || u) && (!u || z || v) && (!u || z || w) && (z || !v || !w) := by
  simp [blockOf,CNF.eval_cons,rename,value,Bool.and_assoc,Bool.or_assoc]

private theorem gadget_projects (x y z u v w : Bool) :
    (x || y || u) && (!u || z || v) && (!u || z || w) && (z || !v || !w)=true →
      (x || y || z)=true := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;> decide

private theorem gadget_lifts (x y z : Bool) (sat : (x || y || z)=true) :
    (x || y || !(x || y)) && (!(!(x || y)) || z || false) &&
      (!(!(x || y)) || z || false) && (z || !false || !false)=true := by
  cases x <;> cases y <;> cases z <;> simp_all

private def lift (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v%2=0 then a (v/2)
  else if v%6=1 then
    let r := f.getD (v/6) []
    !(value a (r.getD 0 (0,false)) || value a (r.getD 1 (0,false)))
  else false

@[local simp] private theorem lift_old (f : CNF Nat) (a : Nat → Bool) :
    lift f a ∘ old = a := by
  funext v
  have even : (2*v)%2=0 := by omega
  have halves : (2*v)/2=v := by omega
  simp only [Function.comp_apply,lift,old,even,ite_true,halves]

private theorem lift_0 (f : CNF Nat) (a : Nat → Bool) {p q r : Literal Nat} {i : Nat}
    (used : (([p,q,r] : Clause Nat),i)∈f.zipIdx) :
    lift f a (fresh i 0)=!(value a p || value a q) := by
  have index := List.mem_zipIdx_iff_getElem?.mp used
  have read : f.getD i []=[p,q,r] := by simp [List.getD_eq_getElem?_getD,index]
  have odd : (6*i+1)%2≠0 := by omega
  have tag : (6*i+1)%6=1 := by omega
  have owner : (6*i+1)/6=i := by omega
  rw [show fresh i 0=6*i+1 by simp [fresh]]
  simp only [lift,odd,ite_false,tag,ite_true,owner,read]
  rfl

@[local simp] private theorem lift_1 (f : CNF Nat) (a : Nat → Bool) (i : Nat) :
    lift f a (fresh i 1)=false := by
  have odd : (6*i+3)%2≠0 := by omega
  have tag : (6*i+3)%6≠1 := by omega
  rw [show fresh i 1=6*i+3 by unfold fresh; omega]
  simp only [lift,odd,tag,ite_false]

@[local simp] private theorem lift_2 (f : CNF Nat) (a : Nat → Bool) (i : Nat) :
    lift f a (fresh i 2)=false := by
  have odd : (6*i+5)%2≠0 := by omega
  have tag : (6*i+5)%6≠1 := by omega
  rw [show fresh i 2=6*i+5 by unfold fresh; omega]
  simp only [lift,odd,tag,ite_false]

theorem split_exact {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    (split f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨a ∘ old,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    obtain ⟨⟨s,i⟩,used,eq⟩ := List.mem_map.mp
      (show r∈f.zipIdx.map Prod.fst by simpa only [List.zipIdx_map_fst] using hr)
    change s=r at eq
    subst s
    obtain ⟨p,q,t,rfl,_,_,_⟩ := unpack (valid r hr)
    have fits : (blockOf i p q t).eval a=true := (CNF.eval_flatMap_eq_true_iff ..).mp model _ used
    rw [block_bits] at fits
    rw [clause_bits]
    exact gadget_projects _ _ _ _ _ _ fits
  · rintro ⟨a,model⟩
    refine ⟨lift f a,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_⟩
    rintro ⟨r,i⟩ used
    have orig := List.fst_mem_of_mem_zipIdx used
    obtain ⟨p,q,t,rfl,_,_,_⟩ := unpack (valid r orig)
    have sat := (CNF.eval_eq_true_iff ..).mp model _ orig
    rw [clause_bits] at sat
    change (blockOf i p q t).eval (lift f a)=true
    rw [block_bits]
    simp only [lift_old,lift_0 f a used,lift_1,lift_2]
    exact gadget_lifts _ _ _ sat

private abbrev names (r : Clause Nat) := r.map Prod.fst

private theorem same_block {i : Nat} {p q r : Literal Nat} {c d : Clause Nat}
    (left : c∈blockOf i p q r) (right : d∈blockOf i p q r)
    (pr : p.1≠r.1) (sub : names c ⊆ names d) : c=d := by
  have rp := Ne.symm pr
  simp only [blockOf,List.mem_cons,List.not_mem_nil,or_false] at left right
  rcases left with rfl | rfl | rfl | rfl <;> rcases right with rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals
    exfalso
    simp [names,rename,pr,rp] at sub

private theorem block_foreign {i j : Nat} {p q r : Literal Nat} {d : Clause Nat}
    (present : d∈blockOf j p q r) (diff : i≠j) {k : Nat} (small : k<3) :
    fresh i k ∉ names d := by
  intro found
  simp only [blockOf,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl <;>
    simp only [names,List.map_cons,List.map_nil,rename,List.mem_cons,List.not_mem_nil,or_false,
      fresh_ne_old,false_or] at found <;>
    first
    | exact diff (fresh_owner small (by decide) found)
    | rcases found with found | found <;> exact diff (fresh_owner small (by decide) found)

private theorem block_local {i : Nat} {p q r : Literal Nat} {d : Clause Nat} (present : d∈blockOf i p q r) :
    ∃ k<3, fresh i k∈names d := by
  simp only [blockOf,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact ⟨0,by decide,by simp⟩
  · exact ⟨0,by decide,by simp⟩
  · exact ⟨0,by decide,by simp⟩
  · exact ⟨1,by decide,by simp⟩

theorem split_separates {f : CNF Nat} (valid : f.IsExactThreeDistinct) {c d : Clause Nat}
    (left : c∈split f) (right : d∈split f) (sub : names c ⊆ names d) : c=d := by
  obtain ⟨⟨s,i⟩,is,used⟩ := List.mem_flatMap.mp left
  obtain ⟨⟨t,j⟩,jt,seen⟩ := List.mem_flatMap.mp right
  by_cases eq : i=j
  · subst j
    have si : f[i]? = some s := List.mem_zipIdx_iff_getElem?.mp is
    have ti : f[i]? = some t := List.mem_zipIdx_iff_getElem?.mp jt
    have same : s=t := Option.some.inj (si.symm.trans ti)
    subst t
    obtain ⟨p,q,r,rfl,_,pr,_⟩ := unpack (valid s (List.fst_mem_of_mem_zipIdx is))
    exact same_block used seen pr sub
  · obtain ⟨p,q,r,rfl,_,_,_⟩ := unpack (valid s (List.fst_mem_of_mem_zipIdx is))
    obtain ⟨x,y,z,rfl,_,_,_⟩ := unpack (valid t (List.fst_mem_of_mem_zipIdx jt))
    obtain ⟨k,small,inside⟩ := block_local (show c∈blockOf i p q r from used)
    exact False.elim (block_foreign (show d∈blockOf j x y z from seen) eq small (sub inside))

def reduce (f : CNF Nat) : Tables := BlindTriples.encode (split f)

theorem reduce_shape {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    ∀ c∈reduce f, BlindTriples.IsOmission c := by
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  exact BlindTriples.table_shape (split_shape valid r hr)

theorem reduce_separated {f : CNF Nat} (valid : f.IsExactThreeDistinct) : Separated (reduce f) := by
  intro c hc d hd different sub
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
  exact different (congrArg BlindTriples.tableOf (split_separates valid hs hr sub).symm)

theorem reduce_exact {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    (reduce f).Satisfiable Table.sem ↔ f.Satisfiable :=
  (exists_congr (BlindTriples.encode_exact (split_shape valid))).trans (split_exact valid)

theorem reduce_nonempty {f : CNF Nat} (nonempty : f≠[]) : reduce f≠[] := by
  cases f with
  | nil => exact False.elim (nonempty rfl)
  | cons _ _ => simp [reduce,BlindTriples.encode,split,block,blockOf]

theorem reduce_declines {f : CNF Nat} (valid : f.IsExactThreeDistinct) (nonempty : f≠[]) :
    decideTables (reduce f)=none :=
  separated_declines (reduce_shape valid) (reduce_separated valid) (reduce_nonempty nonempty)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap
