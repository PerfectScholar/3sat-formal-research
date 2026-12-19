import ResidualNAEQuadraticTwoSumCycleEntryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open TernaryProfile (Spin)

set_option maxHeartbeats 1050000

abbrev RootMenus := Menu × Menu × Menu

def pack (f : Spin → Menu) : RootMenus := (f 0,f 1,f 2)

def read (m : RootMenus) (s : Spin) : Menu :=
  if s == 0 then m.1 else if s == 1 then m.2.1 else m.2.2

theorem read_pack (f : Spin → Menu) (s : Spin) : read (pack f) s = f s := by
  fin_cases s <;> rfl

def link (w : Int) (s t : Spin) : Int := w*TernaryProfile.signed s*TernaryProfile.signed t

def shift (w : Int) (s : Spin) (m : RootMenus) : Menu :=
  alphabet.flatMap fun t => (read m t).map fun o => (o.1,o.2+link w s t)

def present (ps : Profile) : Menu :=
  ps.filterMap fun p => p.2.map (p.1,·)

def initial (l : Layout) (p : Key) (w : Int) : RootMenus :=
  pack fun s => [(lane l p (TernaryProfile.signed s),w*(TernaryProfile.signed s)^2)]

def fuse (ks : List Coord) (w : Int) (left right : RootMenus) : RootMenus :=
  pack fun s => present (table ks [read left s,shift w s right])

theorem present_iff {p : Profile} {u : Coord} {v : Int} :
    (u,v) ∈ present p ↔ (u,some v) ∈ p := by
  constructor
  · intro h
    obtain ⟨⟨k,t⟩,seen,eq⟩ := List.mem_filterMap.mp h
    cases t with
    | none => cases eq
    | some a =>
      have hit : (k,a) = (u,v) := Option.some.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
      exact seen
  · intro h
    exact List.mem_filterMap.mpr ⟨(u,some v),h,rfl⟩

theorem fuse_attained {ks : List Coord} {w : Int} {l r : RootMenus} {s : Spin} {o : Offer}
    (h : o ∈ read (fuse ks w l r) s) :
    ∃ (t : Spin) (a b : Offer), a ∈ read l s ∧ b ∈ read r t ∧
      o = (add a.1 b.1,a.2+b.2+link w s t) := by
  rcases o with ⟨u,v⟩
  rw [fuse,read_pack] at h
  have made := table_attained (table_row_lookup (present_iff.mp h))
  cases made with
  | @cons _ _ a _ _ ha tail =>
    cases tail with
    | @cons _ _ q _ _ hq last =>
      cases last
      obtain ⟨t,_,seen⟩ := List.mem_flatMap.mp hq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp seen
      refine ⟨t,a,b,ha,hb,Prod.ext ?_ (by omega)⟩
      apply congrArg (add a.1)
      rcases b with ⟨x,y⟩
      rcases x with ⟨i,j⟩
      simp [add]

theorem fuse_dominates {n a b : Nat} {w : Int} {l r : RootMenus} {s t : Spin} {x y : Offer}
    (fits : a+b ≤ n) (left : ∀ o ∈ read l s, InBox a o.1)
    (right : ∀ (t : Spin) (o : Offer), o ∈ read r t → InBox b o.1)
    (hx : x ∈ read l s) (hy : y ∈ read r t) :
    ∃ v, (add x.1 y.1,v) ∈ read (fuse (grid n) w l r) s ∧ v ≤ x.2+y.2+link w s t := by
  have moved : (y.1,y.2+link w s t) ∈ shift w s r :=
    List.mem_flatMap.mpr ⟨t,Chain.alphabet_mem t,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
  let ms : List Cycle.BoundedMenu := [(a,read l s),(b,shift w s r)]
  have valid : Cycle.Valid ms := by
    intro m hm o ho
    simp only [ms,List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl
    · exact left o ho
    · obtain ⟨t,_,h⟩ := List.mem_flatMap.mp ho
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact right t q hq
  have sel : Select (ms.map Prod.snd) (add x.1 y.1) (x.2+y.2+link w s t) := by
    have raw : Select (ms.map Prod.snd) (add x.1 (add y.1 (0,0)))
        (x.2+((y.2+link w s t)+0)) := .cons hx (.cons moved .nil)
    have zero : add y.1 (0,0) = y.1 := by obtain ⟨i,j⟩ := y.1; simp [add]
    simpa only [zero,add_zero,Int.add_assoc] using raw
  have room : Cycle.budget ms ≤ n := by simpa [Cycle.budget,ms] using fits
  obtain ⟨v,row,price⟩ := Cycle.table_dominates sel valid room
  exact ⟨v,by rw [fuse,read_pack]; exact present_iff.mpr (lookup_some row),price⟩

theorem fuse_rows (ks : List Coord) (w : Int) (left right : RootMenus) (s : Spin) :
    (read (fuse ks w left right) s).length ≤ ks.length := by
  rw [fuse,read_pack]
  apply (List.length_filterMap_le ..).trans
  rw [table_cons]
  simp [step]

theorem initial_box (l : Layout) (p : Key) (s : Spin) :
    InBox 1 (lane l p (TernaryProfile.signed s)) := by
  exact Chain.delta_bound (l.1.contains p,0,0) s

theorem abs_link_le (w : Int) (s t : Spin) : (link w s t).natAbs ≤ w.natAbs := by
  have size (q : Spin) : (TernaryProfile.signed q).natAbs ≤ 1 := by fin_cases q <;> decide
  simp only [link,Int.natAbs_mul]
  calc
    _ ≤ (w.natAbs*1)*1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (size s)) (size t)
    _ = _ := by simp

#print axioms fuse_attained
#print axioms fuse_dominates
#print axioms fuse_rows

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
