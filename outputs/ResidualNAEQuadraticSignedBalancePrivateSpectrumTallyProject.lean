import ResidualNAEQuadraticSignedBalancePrivateSpectrumDirectionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow)
open CliqueBalance.Recover.Scaled (reachSums reachable_sums_exact)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def mass (v : Vector) : Nat := (Reach.magnitudes v).sum
def names (v : Vector) : List Nat := v.map Prod.fst
def publicPart (outside : List Nat) (v : Vector) : Vector := v.filter fun p=>outside.contains p.1
def hidden (outside : List Nat) (v : Vector) : Vector := v.filter fun p=> !outside.contains p.1

def Valid (cap : Nat) (r : TallyRow) : Prop := (names r.1).Nodup ∧ mass r.1≤cap

def reachable (cap : Nat) (v : Vector) : List Int :=
  (reachSums (List.range (cap+1)) (Reach.magnitudes v)).map fun (s : Nat)=>2*(s:Int)-(mass v:Int)

def box (cap : Nat) : List Int := (List.range (2*cap+1)).map fun (i : Nat)=>(i:Int)-(cap:Int)

def accepts (ds hs : List Int) (t : Int) : Bool := hs.any fun h=>ds.contains (t+h)

def projectedDomain (cap : Nat) (r : TallyRow) (outside : List Nat) : List Int :=
  (box cap).filter (accepts r.2 (reachable cap (hidden outside r.1)))

def project (cap : Nat) (r : TallyRow) (outside : List Nat) : TallyRow :=
  (publicPart outside r.1,projectedDomain cap r outside)

theorem read_agree (a b : Nat→Bool) (v : Vector) (same : ∀ p∈v,a p.1=b p.1) :
    Gram.read a v=Gram.read b v := by
  unfold Gram.read
  congr 1
  apply List.map_congr_left
  intro p pm
  simp [Gram.entryValue,same p pm]

theorem split_read (outside : List Nat) (v : Vector) (a : Nat→Bool) :
    Gram.read a v=Gram.read a (publicPart outside v)+Gram.read a (hidden outside v) := by
  have perm : (publicPart outside v++hidden outside v).Perm v := List.filter_append_perm _ _
  have eq := (perm.map (Gram.entryValue a)).sum_eq
  simpa [Gram.read] using eq.symm

theorem mass_sublist {u v : Vector} (sub : u.Sublist v) : mass u≤mass v :=
  List.Sublist.sum_le_sum (sub.map _) (fun _ _=>Nat.zero_le _)

theorem read_bound (v : Vector) (a : Nat→Bool) : |Gram.read a v|≤(mass v:Int) := by
  induction v with
  | nil => simp [Gram.read,mass,Reach.magnitudes]
  | cons p ps ih =>
    change |Gram.entryValue a p+Gram.read a ps|≤((p.2.natAbs+mass ps:Nat):Int)
    rw [Int.natCast_add]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    rw [Reach.entry_selected]
    split <;> simp

theorem box_exact (cap : Nat) (z : Int) : z∈box cap↔|z|≤(cap:Int) := by
  unfold box
  constructor
  · intro hm
    obtain ⟨i,im,eq⟩ := (List.mem_map (f:=fun (i : Nat)=>(i:Int)-(cap:Int))).mp hm
    have lim := List.mem_range.mp im
    exact abs_le.mpr (by omega)
  · intro fit
    have h := abs_le.mp fit
    let i := (z+(cap:Int)).toNat
    have eq : (i:Int)=z+(cap:Int) := Int.toNat_of_nonneg (by omega)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by omega⟩

theorem reachable_exact (cap : Nat) (v : Vector) (unique : (names v).Nodup) (bounded : mass v≤cap)
    (z : Int) : z∈reachable cap v↔∃ a : Nat→Bool,Gram.read a v=z := by
  constructor
  · intro hit
    obtain ⟨s,sm,eq⟩ := (List.mem_map (f:=fun (s : Nat)=>2*(s:Int)-(mass v:Int))).mp hit
    obtain ⟨ys,sub,read⟩ := (reachable_sums_exact bounded s).mp sm
    obtain ⟨a,ha⟩ := Reach.selected_sublist unique sub
    refine ⟨a,?_⟩
    rw [Reach.read_picked,ha,read]
    exact eq
  · rintro ⟨a,rfl⟩
    let ys := Reach.picked a v
    refine List.mem_map.mpr ⟨ys.sum,(reachable_sums_exact bounded _).mpr ⟨ys,List.filter_sublist.map _,rfl⟩,?_⟩
    exact (Reach.read_picked a v).symm

theorem projected_valid (cap : Nat) (r : TallyRow) (outside : List Nat) (valid : Valid cap r) :
    Valid cap (project cap r outside) := by
  refine ⟨?_,(mass_sublist (List.filter_sublist ..)).trans valid.2⟩
  exact ((List.filter_sublist (p:=fun p : Weight=>outside.contains p.1)).map Prod.fst).nodup valid.1

/-- A count-domain row stays in the same representation after existentially removing its private coordinates. -/
theorem local_exact (cap : Nat) (r : TallyRow) (outside : List Nat) (valid : Valid cap r) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x∈outside,b x=a x) ∧ Direction.Holds b r)↔
    Direction.Holds a (project cap r outside) := by
  let u := publicPart outside r.1
  let v := hidden outside r.1
  have bounded : mass v≤cap := (mass_sublist (List.filter_sublist ..)).trans valid.2
  have nd : (names v).Nodup := ((List.filter_sublist (p:=fun p : Weight=> !outside.contains p.1)).map Prod.fst).nodup valid.1
  have public_scope (p : Weight) (pm : p∈u) : p.1∈outside := List.contains_iff_mem.mp (List.mem_filter.mp pm).2
  have hidden_scope (p : Weight) (pm : p∈v) : p.1∉outside := by
    have h := (List.mem_filter.mp pm).2
    simpa using h
  change _↔Gram.read a u∈(box cap).filter (accepts r.2 (reachable cap v))
  constructor
  · rintro ⟨b,same,fit⟩
    have reach := (reachable_exact cap v nd bounded (Gram.read b v)).mpr ⟨b,rfl⟩
    have agree := read_agree b a u (fun p pm=>same _ (public_scope p pm))
    unfold Direction.Holds at fit
    rw [split_read outside r.1,agree] at fit
    have massU : mass u≤cap := (mass_sublist (List.filter_sublist ..)).trans valid.2
    refine List.mem_filter.mpr ⟨(box_exact cap _).mpr ((read_bound u a).trans (by exact_mod_cast massU)),?_⟩
    exact List.any_eq_true.mpr ⟨Gram.read b v,reach,List.contains_iff_mem.mpr fit⟩
  · intro fit
    obtain ⟨_,ok⟩ := List.mem_filter.mp fit
    obtain ⟨z,zm,works⟩ := List.any_eq_true.mp ok
    obtain ⟨b,read⟩ := (reachable_exact cap v nd bounded z).mp zm
    let out (x : Nat) := if x∈outside then a x else b x
    have publicAgree (p : Weight) (pm : p∈u) : out p.1=a p.1 := by simp [out,public_scope p pm]
    have hiddenAgree (p : Weight) (pm : p∈v) : out p.1=b p.1 := by simp [out,hidden_scope p pm]
    refine ⟨out,fun x xm=>by simp [out,xm],?_⟩
    unfold Direction.Holds
    rw [split_read outside r.1,read_agree out a u publicAgree,read_agree out b v hiddenAgree,read]
    exact List.contains_iff_mem.mp works

theorem domain_bound (cap : Nat) (r : TallyRow) (outside : List Nat) :
    (project cap r outside).2.length≤2*cap+1 := by
  unfold project projectedDomain box
  exact (List.length_filter_le _ _).trans_eq (by simp)

#print axioms read_bound
#print axioms reachable_exact
#print axioms projected_valid
#print axioms local_exact
#print axioms domain_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject

