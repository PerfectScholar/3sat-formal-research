import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Frequency

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow)
set_option maxHeartbeats 2400000

abbrev Entry := Int×Int
abbrev Table := List Entry

def signed (b : Bool) (x : Int) : Int := if b then -x else x

def indicator (ds : List Int) (z : Int) : Int := if ds.contains z then 1 else 0

def advance (h : Int→Int) (w : Int) (b : Bool) (z : Int) : Int :=
  h (-w+z)+signed b (h (w+z))

def signal (h : Int→Int) (m : Mask) (phase : Bool) (v : Vector) (a : Nat→Bool) : Int :=
  h (Gram.read a v)-signed phase (h (Gram.read (flipModel m a) v))

def Active (h : Int→Int) (m : Mask) (phase : Bool) (v : Vector) : Prop :=
  ∃ a : Nat→Bool,signal h m phase v a≠0

def Zero (h : Int→Int) (m : Mask) (phase : Bool) (v : Vector) : Prop :=
  ∀ a : Nat→Bool,signal h m phase v a=0

theorem zero_iff (h : Int→Int) (m : Mask) (phase : Bool) (v : Vector) :
    Zero h m phase v↔¬Active h m phase v := by
  simp only [Zero,Active,not_exists,not_not]

theorem initial_zero (r : TallyRow) (m : Mask) : Zero (indicator r.2) m false r.1↔Stable r m := by
  constructor <;> intro fit a
  · have eq := fit a
    unfold signal signed indicator at eq
    unfold Direction.Holds
    by_cases ax : Gram.read a r.1∈r.2 <;> by_cases bx : Gram.read (flipModel m a) r.1∈r.2 <;> simp_all
  · have eq := fit a
    unfold Direction.Holds at eq
    unfold signal signed indicator
    by_cases ax : Gram.read a r.1∈r.2 <;> by_cases bx : Gram.read (flipModel m a) r.1∈r.2 <;> simp_all

theorem update_tail (p : Weight) (v : Vector) (fresh : p.1∉TallyProject.names v)
    (a : Nat→Bool) (b : Bool) :
    Gram.read (Function.update a p.1 b) v=Gram.read a v := by
  apply TallyProject.read_agree
  intro q qm
  have ne : q.1≠p.1 := fun eq=>fresh (eq ▸ List.mem_map_of_mem qm)
  exact Function.update_of_ne ne _ _

theorem update_flip_tail (p : Weight) (v : Vector) (fresh : p.1∉TallyProject.names v)
    (m : Mask) (a : Nat→Bool) (b : Bool) :
    Gram.read (flipModel m (Function.update a p.1 b)) v=Gram.read (flipModel m a) v := by
  apply TallyProject.read_agree
  intro q qm
  have ne : q.1≠p.1 := fun eq=>fresh (eq ▸ List.mem_map_of_mem qm)
  simp [flipModel,Function.update_of_ne ne]

theorem read_update_cons (p : Weight) (v : Vector) (fresh : p.1∉TallyProject.names v)
    (a : Nat→Bool) (b : Bool) :
    Gram.read (Function.update a p.1 b) (p::v)=(if b then p.2 else -p.2)+Gram.read a v := by
  change Gram.entryValue (Function.update a p.1 b) p+Gram.read (Function.update a p.1 b) v=_
  rw [update_tail p v fresh a b]
  cases b <;> simp [Gram.entryValue,Gram.spinVal]

theorem read_flip_update_cons (p : Weight) (v : Vector) (fresh : p.1∉TallyProject.names v)
    (m : Mask) (a : Nat→Bool) (b : Bool) :
    Gram.read (flipModel m (Function.update a p.1 b)) (p::v)=
      (if b ^^ m.contains p.1 then p.2 else -p.2)+Gram.read (flipModel m a) v := by
  change Gram.entryValue (flipModel m (Function.update a p.1 b)) p+
    Gram.read (flipModel m (Function.update a p.1 b)) v=_
  rw [update_flip_tail p v fresh m a b]
  simp [Gram.entryValue,Gram.spinVal,flipModel]

/-- A head Fourier choice computes the sum or difference of the two
    conditional signals. The rest of the assignment is shared. -/
theorem signal_step (h : Int→Int) (m : Mask) (phase b : Bool) (p : Weight) (v : Vector)
    (fresh : p.1∉TallyProject.names v) (a : Nat→Bool) :
    signal (advance h p.2 b) m (phase ^^ (b && m.contains p.1)) v a=
      signal h m phase (p::v) (Function.update a p.1 false)+
      signed b (signal h m phase (p::v) (Function.update a p.1 true)) := by
  unfold signal advance
  rw [read_update_cons p v fresh a false,read_update_cons p v fresh a true,
    read_flip_update_cons p v fresh m a false,read_flip_update_cons p v fresh m a true]
  cases b <;> cases phase <;> by_cases hm : p.1∈m <;> simp [signed,hm] <;> ring

theorem zero_step (h : Int→Int) (m : Mask) (phase b : Bool) (p : Weight) (v : Vector)
    (fresh : p.1∉TallyProject.names v) (zero : Zero h m phase (p::v)) :
    Zero (advance h p.2 b) m (phase ^^ (b && m.contains p.1)) v := by
  intro a
  rw [signal_step h m phase b p v fresh a,zero _,zero _]
  cases b <;> rfl

theorem active_branch (h : Int→Int) (m : Mask) (phase : Bool) (p : Weight) (v : Vector)
    (fresh : p.1∉TallyProject.names v) (alive : Active h m phase (p::v)) :
    Active (advance h p.2 false) m phase v ∨
      Active (advance h p.2 true) m (phase ^^ m.contains p.1) v := by
  by_contra no
  have z0 : Zero (advance h p.2 false) m phase v := (zero_iff ..).mpr (fun h=>no (Or.inl h))
  have z1 : Zero (advance h p.2 true) m (phase ^^ m.contains p.1) v := (zero_iff ..).mpr (fun h=>no (Or.inr h))
  obtain ⟨a,alive⟩ := alive
  have first := signal_step h m phase false p v fresh a
  have second := signal_step h m phase true p v fresh a
  have first' : 0=signal h m phase (p::v) (Function.update a p.1 false)+signal h m phase (p::v) (Function.update a p.1 true) := by
    simpa [signed,z0 a] using first
  have second' : 0=signal h m phase (p::v) (Function.update a p.1 false)-signal h m phase (p::v) (Function.update a p.1 true) := by
    rw [Bool.true_and,z1 a] at second
    simpa [signed,sub_eq_add_neg] using second
  have at0 : signal h m phase (p::v) (Function.update a p.1 false)=0 := by omega
  have at1 : signal h m phase (p::v) (Function.update a p.1 true)=0 := by omega
  have same : Function.update a p.1 (a p.1)=a := by
    funext x
    by_cases eq : x=p.1
    · subst x; simp
    · exact Function.update_of_ne eq _ _
  cases h : a p.1
  · rw [h] at same
    exact alive (same ▸ at0)
  · rw [h] at same
    exact alive (same ▸ at1)

def lookup (t : Table) (z : Int) : Int :=
  ((t.find? fun p=>p.1==z).map Prod.snd).getD 0

def makeTable (cap : Nat) (h : Int→Int) : Table :=
  (TallyProject.box cap).map fun z=>(z,h z)

theorem lookup_made (cap : Nat) (h : Int→Int) (z : Int) (bounded : |z|≤(cap:Int)) :
    lookup (makeTable cap h) z=h z := by
  have used : (z,h z)∈makeTable cap h := List.mem_map_of_mem ((TallyProject.box_exact cap z).mpr bounded)
  unfold lookup
  cases found : (makeTable cap h).find? (fun p=>p.1==z) with
  | none => exact False.elim ((List.find?_eq_none.mp found) _ used (by simp))
  | some p =>
    have key : p.1=z := beq_iff_eq.mp (List.find?_some (p:=fun p : Entry=>p.1==z) found)
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    change q=z at key
    simp [key]

def Agrees (t : Table) (h : Int→Int) (remaining : Nat) : Prop :=
  ∀ z : Int,|z|≤(remaining:Int)→lookup t z=h z

def seed (cap : Nat) (ds : List Int) : Table := makeTable cap (indicator ds)

theorem seed_agrees (cap : Nat) (ds : List Int) (v : Vector) (bounded : TallyProject.mass v≤cap) :
    Agrees (seed cap ds) (indicator ds) (TallyProject.mass v) :=
  fun z hz=>lookup_made cap _ z (hz.trans (by exact_mod_cast bounded))

def update (cap : Nat) (t : Table) (w : Int) (b : Bool) : Table := makeTable cap (advance (lookup t) w b)

theorem update_agrees (cap : Nat) (t : Table) (h : Int→Int) (p : Weight) (v : Vector) (b : Bool)
    (bounded : TallyProject.mass (p::v)≤cap) (valid : Agrees t h (TallyProject.mass (p::v))) :
    Agrees (update cap t p.2 b) (advance h p.2 b) (TallyProject.mass v) := by
  intro z hz
  have bm : p.2.natAbs+TallyProject.mass v≤cap := bounded
  have hzcap : |z|≤(cap:Int) := hz.trans (by exact_mod_cast (show TallyProject.mass v≤cap by omega))
  rw [update,lookup_made cap _ z hzcap]
  have wabs : |p.2|=(p.2.natAbs:Int) := Int.abs_eq_natAbs _
  have left : |-p.2+z|≤(TallyProject.mass (p::v):Int) := by
    apply (abs_add_le _ _).trans
    rw [abs_neg,wabs]
    change _≤((p.2.natAbs+TallyProject.mass v:Nat):Int)
    push_cast
    omega
  have right : |p.2+z|≤(TallyProject.mass (p::v):Int) := by
    apply (abs_add_le _ _).trans
    rw [wabs]
    change _≤((p.2.natAbs+TallyProject.mass v:Nat):Int)
    push_cast
    omega
  simp [advance,valid _ left,valid _ right]

def active (cap : Nat) (m : Mask) (v : Vector) (t : Table) (phase : Bool) : Bool :=
  (splitPoints cap v m).any fun p=>lookup t (p.1+p.2)!=signed phase (lookup t (-p.1+p.2))

theorem active_exact (cap : Nat) (m : Mask) (v : Vector) (t : Table) (h : Int→Int) (phase : Bool)
    (unique : (TallyProject.names v).Nodup) (bounded : TallyProject.mass v≤cap)
    (valid : Agrees t h (TallyProject.mass v)) : active cap m v t phase=true↔Active h m phase v := by
  constructor
  · intro yes
    obtain ⟨p,pm,neq⟩ := List.any_eq_true.mp yes
    obtain ⟨a,one,two⟩ := (split_points_exact cap v m unique bounded p).mp pm
    have l := valid _ (TallyProject.read_bound v a)
    have r := valid _ (TallyProject.read_bound v (flipModel m a))
    refine ⟨a,?_⟩
    unfold signal
    rw [one] at l
    rw [two] at r
    rw [one,two]
    simpa [l,r,sub_ne_zero] using neq
  · rintro ⟨a,neq⟩
    let x := Gram.read a (TallyProject.publicPart m v)
    let y := Gram.read a (TallyProject.hidden m v)
    have reads : Gram.read a v=x+y ∧ Gram.read (flipModel m a) v= -x+y :=
      ⟨TallyProject.split_read m v a,by rw [←read_flip,flip_parts]⟩
    have live := (split_points_exact cap v m unique bounded (x,y)).mpr ⟨a,reads⟩
    refine List.any_eq_true.mpr ⟨(x,y),live,?_⟩
    have l := valid _ (TallyProject.read_bound v a)
    have r := valid _ (TallyProject.read_bound v (flipModel m a))
    rw [reads.1] at l
    rw [reads.2] at r
    unfold signal at neq
    rw [reads.1,reads.2] at neq
    simpa [l,r,sub_ne_zero] using neq

def parity : Mask→Mask→Bool
  | [],_=>false
  | x::xs,m=>m.contains x ^^ parity xs m

def seek (cap : Nat) (m : Mask) : Vector→Table→Bool→Mask
  | [],_,_=>[]
  | p::v,t,phase=>
    let zero := update cap t p.2 false
    if active cap m v zero phase then seek cap m v zero phase
    else p.1::seek cap m v (update cap t p.2 true) (phase ^^ m.contains p.1)

theorem seek_spec (cap : Nat) (m : Mask) (v : Vector) (t : Table) (h : Int→Int) (phase : Bool)
    (unique : (TallyProject.names v).Nodup) (bounded : TallyProject.mass v≤cap)
    (valid : Agrees t h (TallyProject.mass v)) (alive : Active h m phase v) :
    (phase ^^ parity (seek cap m v t phase) m)=true ∧
      ∀ n θ,Zero h n θ v→(θ ^^ parity (seek cap m v t phase) n)=false := by
  induction v generalizing t h phase with
  | nil =>
    obtain ⟨a,alive⟩ := alive
    have ph : phase=true := by
      cases phase <;> simp [signal,signed,Gram.read] at alive ⊢
    have hz : h 0≠0 := by
      intro hx
      simp [signal,Gram.read,hx,ph,signed] at alive
    constructor
    · simp [seek,parity,ph]
    · intro n θ zero
      have done := zero a
      cases θ with
      | false => rfl
      | true => simp [seek,parity,signal,signed,Gram.read] at done ⊢; omega
  | cons p v ih =>
    have nd := List.nodup_cons.mp unique
    have tailBound : TallyProject.mass v≤cap := (TallyProject.mass_sublist (List.sublist_cons_self ..)).trans bounded
    let tz := update cap t p.2 false
    have vz := update_agrees cap t h p v false bounded valid
    cases first : active cap m v tz phase with
    | true =>
      have az := (active_exact cap m v tz (advance h p.2 false) phase nd.2 tailBound vz).mp first
      obtain ⟨yes,all⟩ := ih tz _ phase nd.2 tailBound vz az
      change (phase ^^ parity (if active cap m v tz phase then seek cap m v tz phase else p.1::seek cap m v (update cap t p.2 true) (phase ^^ m.contains p.1)) m)=true ∧ _
      constructor
      · simpa only [first,ite_true] using yes
      · intro n θ z
        have z' := zero_step h n θ false p v nd.1 z
        simp only [Bool.false_and,Bool.xor_false] at z'
        simpa only [seek,first,ite_true,tz] using all n θ z'
    | false =>
      have notZero : ¬Active (advance h p.2 false) m phase v := by
        intro live
        have test := (active_exact cap m v tz (advance h p.2 false) phase nd.2 tailBound vz).mpr live
        rw [first] at test
        contradiction
      have atOne := (active_branch h m phase p v nd.1 alive).resolve_left notZero
      have v1 := update_agrees cap t h p v true bounded valid
      obtain ⟨yes,all⟩ := ih (update cap t p.2 true) _ (phase ^^ m.contains p.1) nd.2 tailBound v1 atOne
      constructor
      · simpa only [seek,show active cap m v (update cap t p.2 false) phase=false from first,Bool.false_eq_true,ite_false,parity,Bool.xor_assoc] using yes
      · intro n θ z
        have z' := zero_step h n θ true p v nd.1 z
        simp only [Bool.true_and] at z'
        simpa only [seek,show active cap m v (update cap t p.2 false) phase=false from first,Bool.false_eq_true,ite_false,parity,Bool.xor_assoc] using all n (θ ^^ n.contains p.1) z'

def separate (cap : Nat) (r : TallyRow) (m : Mask) : Option Mask :=
  if splitCheck cap r m then none else some (seek cap m r.1 (seed cap r.2) false)

theorem separate_exact (cap : Nat) (r : TallyRow) (m : Mask) (valid : TallyProject.Valid cap r) :
    separate cap r m=none↔Stable r m := by
  unfold separate
  rw [←split_check_exact cap r m valid]
  cases splitCheck cap r m <;> simp

theorem separates_all_periods (cap : Nat) (r : TallyRow) (m f : Mask) (valid : TallyProject.Valid cap r)
    (hit : separate cap r m=some f) :
    parity f m=true ∧ ∀ n,Stable r n→parity f n=false := by
  unfold separate at hit
  split at hit
  · contradiction
  · rename_i no
    obtain rfl := Option.some.inj hit
    have alive : Active (indicator r.2) m false r.1 := by
      by_contra dead
      have stable := (initial_zero r m).mp ((zero_iff ..).mpr dead)
      exact no ((split_check_exact cap r m valid).mpr stable)
    obtain ⟨yes,all⟩ := seek_spec cap m r.1 (seed cap r.2) (indicator r.2) false valid.1 valid.2 (seed_agrees cap r.2 r.1 valid.2) alive
    exact ⟨by simpa using yes,fun n stable=>by simpa using all n false ((initial_zero r n).mpr stable)⟩

abbrev Walk := Vector×Table×Bool×Mask

def walkStep (cap : Nat) (m : Mask) (s : Walk) : Walk :=
  match s.1 with
  | []=>s
  | p::v=>
    let zero := update cap s.2.1 p.2 false
    if active cap m v zero s.2.2.1 then (v,zero,s.2.2.1,s.2.2.2)
    else (v,update cap s.2.1 p.2 true,s.2.2.1 ^^ m.contains p.1,p.1::s.2.2.2)

theorem walk_eq (cap : Nat) (m : Mask) (v : Vector) (t : Table) (phase : Bool) (acc : Mask) :
    ((walkStep cap m)^[v.length] (v,t,phase,acc)).2.2.2=(seek cap m v t phase).reverse++acc := by
  induction v generalizing t phase acc with
  | nil => rfl
  | cons p v ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    cases h : active cap m v (update cap t p.2 false) phase <;>
      simp [walkStep,seek,h,ih]

def run (cap : Nat) (r : TallyRow) (m : Mask) : Mask :=
  ((walkStep cap m)^[r.1.length] (r.1,seed cap r.2,false,[])).2.2.2.reverse

theorem run_eq (cap : Nat) (r : TallyRow) (m : Mask) : run cap r m=seek cap m r.1 (seed cap r.2) false := by
  unfold run
  rw [walk_eq]
  simp

theorem seek_scope (cap : Nat) (m : Mask) (v : Vector) (t : Table) (phase : Bool) :
    seek cap m v t phase⊆TallyProject.names v := by
  induction v generalizing t phase with
  | nil => simp [seek,TallyProject.names]
  | cons p v ih =>
    cases h : active cap m v (update cap t p.2 false) phase with
    | true =>
      simp only [seek,h,ite_true]
      exact fun x hx=>List.mem_cons_of_mem _ (ih _ _ hx)
    | false =>
      simp only [seek,h,Bool.false_eq_true,ite_false]
      intro x hx
      rcases List.mem_cons.mp hx with eq|tail
      · subst x; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ tail)

theorem seek_nodup (cap : Nat) (m : Mask) (v : Vector) (t : Table) (phase : Bool)
    (unique : (TallyProject.names v).Nodup) : (seek cap m v t phase).Nodup := by
  induction v generalizing t phase with
  | nil => simp [seek]
  | cons p v ih =>
    have nd := List.nodup_cons.mp unique
    cases h : active cap m v (update cap t p.2 false) phase with
    | true =>
      simp only [seek,h,ite_true]
      exact ih _ _ nd.2
    | false =>
      simp only [seek,h,Bool.false_eq_true,ite_false]
      exact List.nodup_cons.mpr ⟨fun used=>nd.1 (seek_scope _ _ _ _ _ used),ih _ _ nd.2⟩

#print axioms initial_zero
#print axioms signal_step
#print axioms active_branch
#print axioms update_agrees
#print axioms active_exact
#print axioms seek_spec
#print axioms separates_all_periods
#print axioms run_eq
#print axioms seek_scope
#print axioms seek_nodup

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Frequency

