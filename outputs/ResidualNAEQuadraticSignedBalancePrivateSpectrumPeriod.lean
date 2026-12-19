import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagBasis

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow)
set_option maxHeartbeats 1800000

abbrev Mask := List Nat

def flipModel (m : Mask) (a : Nat→Bool) (x : Nat) : Bool := a x ^^ m.contains x

def flipWeight (m : Mask) (p : Weight) : Weight := (p.1,if m.contains p.1 then -p.2 else p.2)

def flipVector (m : Mask) (v : Vector) : Vector := v.map (flipWeight m)

theorem read_flip (m : Mask) (v : Vector) (a : Nat→Bool) :
    Gram.read a (flipVector m v)=Gram.read (flipModel m a) v := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    change Gram.entryValue a (flipWeight m p)+Gram.read a (flipVector m ps)=
      Gram.entryValue (flipModel m a) p+Gram.read (flipModel m a) ps
    rw [ih]
    by_cases h : p.1∈m <;> cases b : a p.1 <;>
      simp [Gram.entryValue,Gram.spinVal,flipWeight,flipModel,h,b]

theorem mass_flip (m : Mask) (v : Vector) : TallyProject.mass (flipVector m v)=TallyProject.mass v := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    change (flipWeight m p).2.natAbs+TallyProject.mass (flipVector m ps)=p.2.natAbs+TallyProject.mass ps
    rw [ih]
    by_cases h : p.1∈m <;> simp [flipWeight,h]

def Stable (r : TallyRow) (m : Mask) : Prop :=
  ∀ a : Nat→Bool,Direction.Holds a r↔Direction.Holds (flipModel m a) r

def check (cap : Nat) (r : TallyRow) (m : Mask) : Bool :=
  (JointReach.reach cap (JointReach.align r.1 (flipVector m r.1))).all
    fun z=>r.2.contains z.1==r.2.contains z.2

theorem check_exact (cap : Nat) (r : TallyRow) (m : Mask) (bounded : TallyProject.mass r.1≤cap) :
    check cap r m=true↔Stable r m := by
  have flipBound : TallyProject.mass (flipVector m r.1)≤cap := by rwa [mass_flip]
  constructor
  · intro h a
    let z := (Gram.read a r.1,Gram.read a (flipVector m r.1))
    have reach := (JointReach.aligned_reachable cap _ _ bounded flipBound z).mpr ⟨a,rfl⟩
    have eq := beq_iff_eq.mp (List.all_eq_true.mp h z reach)
    unfold Direction.Holds
    rw [←List.contains_iff_mem,←List.contains_iff_mem,←read_flip m r.1 a]
    exact eq ▸ Iff.rfl
  · intro h
    apply List.all_eq_true.mpr
    intro z zm
    obtain ⟨a,eq⟩ := (JointReach.aligned_reachable cap _ _ bounded flipBound z).mp zm
    rw [←eq]
    apply beq_iff_eq.mpr
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem,read_flip]
    exact h a

theorem check_reject (cap : Nat) (r : TallyRow) (m : Mask) (bounded : TallyProject.mass r.1≤cap) :
    check cap r m=false↔∃ a : Nat→Bool,
      ¬ (Direction.Holds a r↔Direction.Holds (flipModel m a) r) := by
  rw [←Bool.not_eq_true,check_exact cap r m bounded]
  simp only [Stable,not_forall]

def xorMask (m n : Mask) : Mask := (m.filter (fun x=> !n.contains x))++(n.filter (fun x=> !m.contains x))

theorem xorMask_contains (m n : Mask) (x : Nat) :
    (xorMask m n).contains x=(m.contains x ^^ n.contains x) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  simp only [xorMask,List.mem_append,List.mem_filter,Bool.not_eq_true']
  cases a : m.contains x <;> cases b : n.contains x <;>
    simp_all

theorem flip_xor (m n : Mask) (a : Nat→Bool) : flipModel m (flipModel n a)=flipModel (xorMask m n) a := by
  funext x
  simp only [flipModel,xorMask_contains]
  cases a x <;> cases m.contains x <;> cases n.contains x <;> rfl

theorem stable_closed (r : TallyRow) (m n : Mask) (hm : Stable r m) (hn : Stable r n) :
    Stable r (xorMask m n) := by
  intro a
  exact (hn a).trans (flip_xor m n a ▸ hm (flipModel n a))

theorem flip_parts (m : Mask) (v : Vector) (a : Nat→Bool) :
    Gram.read a (flipVector m v)=-(Gram.read a (TallyProject.publicPart m v))+Gram.read a (TallyProject.hidden m v) := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1∈m
    · simp [flipVector,flipWeight,TallyProject.publicPart,TallyProject.hidden,Gram.read,Gram.entryValue,h] at ih ⊢
      rw [ih]
      ring
    · simp [flipVector,flipWeight,TallyProject.publicPart,TallyProject.hidden,Gram.read,Gram.entryValue,h] at ih ⊢
      rw [ih]
      ring

theorem split_reachable (cap : Nat) (v : Vector) (m : Mask) (unique : (TallyProject.names v).Nodup)
    (bounded : TallyProject.mass v≤cap) (x y : Int) :
    x∈TallyProject.reachable cap (TallyProject.publicPart m v) ∧ y∈TallyProject.reachable cap (TallyProject.hidden m v)↔
    ∃ a : Nat→Bool,Gram.read a v=x+y ∧ Gram.read (flipModel m a) v= -x+y := by
  let l := TallyProject.publicPart m v
  let r := TallyProject.hidden m v
  have subL : l.Sublist v := List.filter_sublist
  have subR : r.Sublist v := List.filter_sublist
  have left := TallyProject.reachable_exact cap l ((subL.map Prod.fst).nodup unique) ((TallyProject.mass_sublist subL).trans bounded)
  have right := TallyProject.reachable_exact cap r ((subR.map Prod.fst).nodup unique) ((TallyProject.mass_sublist subR).trans bounded)
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨a,ha⟩ := (left x).mp hx
    obtain ⟨b,hb⟩ := (right y).mp hy
    let c (v : Nat) := if v∈m then a v else b v
    have agreesL : Gram.read c l=Gram.read a l := by
      apply TallyProject.read_agree
      intro p pm
      have used := List.contains_iff_mem.mp (List.mem_filter.mp pm).2
      simp [c,used]
    have agreesR : Gram.read c r=Gram.read b r := by
      apply TallyProject.read_agree
      intro p pm
      have off : p.1∉m := by simpa [List.contains_iff_mem] using (List.mem_filter.mp pm).2
      simp [c,off]
    refine ⟨c,?_,?_⟩
    · rw [TallyProject.split_read m v c,show TallyProject.publicPart m v=l from rfl,
        show TallyProject.hidden m v=r from rfl,agreesL,agreesR,ha,hb]
    · rw [←read_flip,flip_parts,show TallyProject.publicPart m v=l from rfl,
        show TallyProject.hidden m v=r from rfl,agreesL,agreesR,ha,hb]
  · rintro ⟨a,ha,hb⟩
    rw [TallyProject.split_read m v a] at ha
    rw [←read_flip,flip_parts] at hb
    change Gram.read a l+Gram.read a r=x+y at ha
    change -(Gram.read a l)+Gram.read a r= -x+y at hb
    exact ⟨(left x).mpr ⟨a,by omega⟩,(right y).mpr ⟨a,by omega⟩⟩

def splitPoints (cap : Nat) (v : Vector) (m : Mask) : List JointReach.Point :=
  let xs := TallyProject.reachable cap (TallyProject.publicPart m v)
  let ys := TallyProject.reachable cap (TallyProject.hidden m v)
  xs.flatMap fun x=>ys.map fun y=>(x,y)

theorem split_points_exact (cap : Nat) (v : Vector) (m : Mask) (unique : (TallyProject.names v).Nodup)
    (bounded : TallyProject.mass v≤cap) (p : JointReach.Point) :
    p∈splitPoints cap v m↔∃ a : Nat→Bool,Gram.read a v=p.1+p.2 ∧ Gram.read (flipModel m a) v= -p.1+p.2 := by
  have both : p∈splitPoints cap v m↔p.1∈TallyProject.reachable cap (TallyProject.publicPart m v) ∧
      p.2∈TallyProject.reachable cap (TallyProject.hidden m v) := by
    rcases p with ⟨x,y⟩
    simp [splitPoints,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  exact both.trans (split_reachable cap v m unique bounded p.1 p.2)

def splitCheck (cap : Nat) (r : TallyRow) (m : Mask) : Bool :=
  (splitPoints cap r.1 m).all fun p=>r.2.contains (p.1+p.2)==r.2.contains (-p.1+p.2)

theorem split_check_exact (cap : Nat) (r : TallyRow) (m : Mask) (valid : TallyProject.Valid cap r) :
    splitCheck cap r m=true↔Stable r m := by
  constructor
  · intro h a
    let x := Gram.read a (TallyProject.publicPart m r.1)
    let y := Gram.read a (TallyProject.hidden m r.1)
    have reads : Gram.read a r.1=x+y ∧ Gram.read (flipModel m a) r.1= -x+y :=
      ⟨TallyProject.split_read m r.1 a,by rw [←read_flip,flip_parts]⟩
    have both := (split_points_exact cap r.1 m valid.1 valid.2 (x,y)).mpr ⟨a,reads⟩
    have eq : r.2.contains (x+y)=r.2.contains (-x+y) := beq_iff_eq.mp (List.all_eq_true.mp h _ both)
    unfold Direction.Holds
    rw [reads.1,reads.2,←List.contains_iff_mem,←List.contains_iff_mem,eq]
  · intro h
    apply List.all_eq_true.mpr
    intro p used
    obtain ⟨a,hx,hy⟩ := (split_points_exact cap r.1 m valid.1 valid.2 p).mp used
    have stable := h a
    unfold Direction.Holds at stable
    rw [hx,hy] at stable
    exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using stable))

def localCandidates (r : TallyRow) : List Mask :=
  let ns := TallyProject.names r.1
  (ns.map (fun v=>[v]))++(CliqueBalance.pairs ns).map (fun p=>[p.1,p.2])++[ns]

def localPeriods (cap : Nat) (r : TallyRow) : List Mask :=
  (localCandidates r).filter (splitCheck cap r)

theorem local_sound (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (m : Mask)
    (used : m∈localPeriods cap r) : Stable r m :=
  (split_check_exact cap r m valid).mp (List.mem_filter.mp used).2

#print axioms read_flip
#print axioms mass_flip
#print axioms check_exact
#print axioms check_reject
#print axioms stable_closed
#print axioms split_reachable
#print axioms split_points_exact
#print axioms split_check_exact
#print axioms local_sound

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period

