import ResidualPhaseRelativeBorderPortChainEdge
import CslibFrontier.Foundations.Data.BitString.ListParity

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.ParityLift

open Cslib Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString

def flag (i : Nat) : Nat := 2*i+1

theorem flag_ne_name (i v : Nat) : flag i≠firstName v := by
  simp only [flag,firstName]
  omega

private theorem flag_injective : Function.Injective flag := by
  intro i j h
  simp only [flag] at h
  omega

private theorem name_injective : Function.Injective firstName := by
  intro i j h
  simp only [firstName] at h
  omega

def mark (bits : List Bool) : List Bool := bits++[wordParity bits]

theorem mark_even (bits : List Bool) : wordParity (mark bits)=false := by
  simp [mark,wordParity_eq_sum,List.sum_append,Bool.add_eq_xor]

def relation (r : Table) : Table := ⟨r.arity+1,r.rows.map mark⟩

theorem relation_row_count (r : Table) : (relation r).rows.length=r.rows.length := by
  simp [relation]

theorem relation_formed (r : Table) : (relation r).wellFormed=true ↔ r.wellFormed=true := by
  rw [Table.wellFormed_eq_true,Table.wellFormed_eq_true]
  simp [relation,mark]

theorem relation_sem (r : Table) (bits : List Bool) (b : Bool) :
    (relation r).sem (bits++[b])=true ↔ r.sem bits=true ∧ b=wordParity bits := by
  rw [Table.sem_eq_true,Table.sem_eq_true,relation_formed,and_assoc]
  apply and_congr_right'
  change bits++[b]∈r.rows.map mark ↔ bits∈r.rows ∧ b=wordParity bits
  constructor
  · intro h
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,tag⟩ := List.append_singleton_inj.mp eq
    exact ⟨hw,tag.symm⟩
  · rintro ⟨present,rfl⟩
    exact List.mem_map_of_mem present

def constraint (p : Constraint Table Nat × Nat) : Constraint Table Nat :=
  ⟨relation p.1.rel,p.1.scope.map firstName++[flag p.2]⟩

theorem constraint_width (p : Constraint Table Nat × Nat) :
    (constraint p).scope.length=p.1.scope.length+1 := by simp [constraint]

theorem constraint_even (p : Constraint Table Nat × Nat)
    {x : Fin (constraint p).scope.length → Bool} (hx : x∈Allowed (constraint p)) :
    parityOn Finset.univ x=false := by
  have seen := (Table.sem_eq_true.mp hx).2
  obtain ⟨w,_,eq⟩ := List.mem_map.mp seen
  rw [← wordParity_ofFn,← eq,mark_even]

theorem constraint_exact (p : Constraint Table Nat × Nat) (a : Nat → Bool) :
    (constraint p).eval Table.sem a=true ↔
      p.1.eval Table.sem (a ∘ firstName)=true ∧ a (flag p.2)=wordParity (p.1.scope.map (a ∘ firstName)) := by
  simpa only [constraint,Constraint.eval,List.map_append,List.map_map,List.map_cons,List.map_nil] using
    relation_sem p.1.rel (p.1.scope.map (a ∘ firstName)) (a (flag p.2))

def liftFrom (i : Nat) (f : CSP Table Nat) : CSP Table Nat := (f.zipIdx i).map constraint

def lift (f : CSP Table Nat) : CSP Table Nat := liftFrom 0 f

theorem lift_length (f : CSP Table Nat) : (lift f).length=f.length := by simp [lift,liftFrom]

private def extend (f : CSP Table Nat) (a : Nat → Bool) (n : Nat) : Bool :=
  if n%2=0 then a (n/2)
  else wordParity ((f[n/2]?.map (fun c => c.scope.map a)).getD [])

private theorem extend_name (f : CSP Table Nat) (a : Nat → Bool) :
    extend f a ∘ firstName=a := by
  funext v
  have even : firstName v%2=0 := by unfold firstName; omega
  simp [extend,even,firstName_decode]

private theorem extend_flag (f : CSP Table Nat) (a : Nat → Bool) {c : Constraint Table Nat}
    {i : Nat} (present : (c,i)∈f.zipIdx) :
    extend f a (flag i)=wordParity (c.scope.map a) := by
  have odd : flag i%2≠0 := by unfold flag; omega
  have index : flag i/2=i := by unfold flag; omega
  simp [extend,odd,index,List.mk_mem_zipIdx_iff_getElem?.mp present]

theorem lift_projection (f : CSP Table Nat) (a : Nat → Bool) :
    f.eval Table.sem a=true ↔
      ∃ b : Nat → Bool, (lift f).eval Table.sem b=true ∧ b ∘ firstName=a := by
  constructor
  · intro ha
    refine ⟨extend f a,List.all_eq_true.mpr ?_,extend_name f a⟩
    intro d hd
    obtain ⟨⟨c,i⟩,mem,rfl⟩ := List.mem_map.mp hd
    apply (constraint_exact _ _).mpr
    rw [extend_name f a]
    exact ⟨List.all_eq_true.mp ha _ (List.fst_mem_of_mem_zipIdx mem),extend_flag f a mem⟩
  · rintro ⟨b,hb,rfl⟩
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,hi⟩ := List.getElem?_of_mem hc
    have seen : constraint (c,i)∈lift f :=
      List.mem_map_of_mem (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
    exact ((constraint_exact _ _).mp (List.all_eq_true.mp hb _ seen)).1

theorem lift_exact (f : CSP Table Nat) : (lift f).Satisfiable Table.sem ↔ f.Satisfiable Table.sem := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b ∘ firstName,(lift_projection f _).mpr ⟨b,hb,rfl⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := (lift_projection f a).mp ha
    exact ⟨b,hb⟩

theorem lift_scope_nodup (f : CSP Table Nat) (distinct : ∀ c∈f, c.scope.Nodup) :
    ∀ d∈lift f, d.scope.Nodup := by
  intro d hd
  obtain ⟨⟨c,i⟩,used,rfl⟩ := List.mem_map.mp hd
  apply List.nodup_append.mpr
  refine ⟨(distinct c (List.fst_mem_of_mem_zipIdx used)).map name_injective,by simp,?_⟩
  intro n hn m hm
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hn
  obtain rfl := List.mem_singleton.mp hm
  exact (flag_ne_name i v).symm

private theorem vars_step (f : CSP Table Nat) (c : Constraint Table Nat) (i : Nat) :
    (liftFrom i (c::f)).vars=(c.scope.map firstName++[flag i])++(liftFrom (i+1) f).vars := rfl

private theorem count_names (f : CSP Table Nat) (i v : Nat) :
    (liftFrom i f).vars.count (firstName v)=f.vars.count v := by
  induction f generalizing i with
  | nil => rfl
  | cons c tail ih =>
    rw [vars_step,List.count_append,List.count_append,List.count_map_of_injective _ _ name_injective,
      List.count_singleton,ih]
    change _=(c.scope++CSP.vars tail).count v
    simp [flag_ne_name,List.count_append]

private theorem count_flags (f : CSP Table Nat) (i j : Nat) :
    (liftFrom i f).vars.count (flag j) = if i ≤ j ∧ j < i + f.length then 1 else 0 := by
  induction f generalizing i with
  | nil => simp [liftFrom,CSP.vars]
  | cons c tail ih =>
    have absent : flag j∉c.scope.map firstName := by
      intro hit
      obtain ⟨v,_,eq⟩ := List.mem_map.mp hit
      exact flag_ne_name j v eq.symm
    rw [vars_step,List.count_append,List.count_append,List.count_eq_zero.mpr absent,
      List.count_singleton,ih]
    have same : flag i=flag j ↔ i=j := ⟨fun h => flag_injective h,congrArg flag⟩
    simp only [beq_iff_eq,same,Nat.zero_add,List.length_cons]
    split_ifs <;> omega

theorem lift_count_name (f : CSP Table Nat) (v : Nat) :
    (lift f).vars.count (firstName v)=f.vars.count v := count_names f 0 v

theorem lift_count_flag (f : CSP Table Nat) (i : Nat) :
    (lift f).vars.count (flag i)=if i<f.length then 1 else 0 := by simp [lift,count_flags]

theorem lift_count_le (f : CSP Table Nat) (cap : ∀ v, f.vars.count v≤2) (n : Nat) :
    (lift f).vars.count n≤2 := by
  have either : n=firstName (n/2) ∨ n=flag (n/2) := by
    simp only [firstName,flag]
    omega
  rcases either with even | odd
  · rw [even,lift_count_name]
    exact cap _
  · rw [odd,lift_count_flag]
    split <;> decide

def project {I J : Type} (r : Set (I ⊕ J → Bool)) : Set (I → Bool) :=
  {x | ∃ y : J → Bool, Sum.elim x y∈r}

theorem project_exchange {I J : Type} [DecidableEq I] [DecidableEq J]
    {r : Set (I ⊕ J → Bool)} (exchange : IsDeltaMatroid r) :
    IsDeltaMatroid (project r) := by
  constructor
  · obtain ⟨w,hw⟩ := exchange.nonempty
    refine ⟨w ∘ Sum.inl,w ∘ Sum.inr,?_⟩
    convert hw using 1
    funext k
    cases k <;> rfl
  · intro x y hx hy i diff
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    obtain ⟨k,other,flip⟩ := exchange.exchange hu hv (i := Sum.inl i) diff
    let w := flipOn {Sum.inl i,k} (Sum.elim x u)
    have available : w∈r := flip
    cases k with
    | inl j =>
      refine ⟨j,other,w ∘ Sum.inr,?_⟩
      have same : Sum.elim (flipOn {i,j} x) (w ∘ Sum.inr)=w := by
        funext a
        cases a with
        | inl z => simp [w,flipOn_apply]
        | inr z => rfl
      rwa [same]
    | inr j =>
      refine ⟨i,diff,w ∘ Sum.inr,?_⟩
      have same : Sum.elim (flipOn {i,i} x) (w ∘ Sum.inr)=w := by
        funext a
        cases a with
        | inl z => simp [w,flipOn_apply]
        | inr z => rfl
      rwa [same]

def constantThree : Set (Fin 3 → Bool) := {fun _ => false,fun _ => true}

theorem constantThree_no_exchange : ¬ IsDeltaMatroid constantThree := by
  intro h
  obtain ⟨j,_,flip⟩ := h.exchange (show (fun _ => false)∈constantThree by simp [constantThree])
    (show (fun _ => true)∈constantThree by simp [constantThree]) (i := 0) (by decide)
  simp only [constantThree,Set.mem_insert_iff,Set.mem_singleton_iff] at flip
  rcases flip with zero | one
  · have value := congrFun zero 0
    simp [flipOn_apply] at value
  · have first : (1 : Fin 3)=j := by
      simpa [flipOn_apply,show (1 : Fin 3)≠0 by decide] using congrFun one 1
    have second : (2 : Fin 3)=j := by
      simpa [flipOn_apply,show (2 : Fin 3)≠0 by decide] using congrFun one 2
    exact (by decide : (1 : Fin 3)≠2) (first.trans second.symm)

theorem no_single_exchange_summary (J : Type) [DecidableEq J]
    (r : Set (Fin 3 ⊕ J → Bool)) (exactness : project r=constantThree) :
    ¬ IsDeltaMatroid r :=
  fun exchange => constantThree_no_exchange (exactness ▸ project_exchange exchange)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.ParityLift
