import ResidualChainResourceLiveDemand
import ResidualChainResourceHardnessSat
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

/-! Private occurrence variables joined to the source variable by two binary implications. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split

open Cslib.Logic.PL

set_option maxHeartbeats 700000

def hub (v : Nat) : Nat := 2*v

def copy (i v : Nat) : Nat := 2*Nat.pair i v+1

def copyLit (i : Nat) (l : Literal Nat) : Literal Nat := (copy i l.1,l.2)

def body (p : Clause Nat × Nat) : Clause Nat := p.1.map (copyLit p.2)

def sites (f : CNF Nat) : List (Nat × Nat) :=
  f.zipIdx.flatMap fun p => p.1.map fun l => (p.2,l.1)

def wire (b : Bool) (p : Nat × Nat) : Clause Nat :=
  if b then [(hub p.2,false),(copy p.1 p.2,true)]
  else [(copy p.1 p.2,false),(hub p.2,true)]

def split (f : CNF Nat) : CNF Nat := f.zipIdx.map body ++ (sites f).map (wire true) ++ (sites f).map (wire false)

theorem copy_eq {i j v w : Nat} (h : copy i v = copy j w) : i = j ∧ v = w := by
  have same : Nat.pair i v = Nat.pair j w := by unfold copy at h; omega
  simpa only [Nat.unpair_pair,Prod.mk.injEq] using congrArg Nat.unpair same

theorem hub_ne_copy (v i w : Nat) : hub v ≠ copy i w := by
  unfold hub copy
  omega

theorem zip_at_eq {rows : CNF Nat} {r s : Clause Nat} {i : Nat}
    (a : (r,i) ∈ rows.zipIdx) (b : (s,i) ∈ rows.zipIdx) : r = s :=
  Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp a).symm.trans (List.mk_mem_zipIdx_iff_getElem?.mp b))

theorem site_iff {f : CNF Nat} {i v : Nat} : (i,v) ∈ sites f ↔ ∃ r, (r,i) ∈ f.zipIdx ∧ v ∈ r.map Prod.fst := by
  constructor
  · intro mem
    obtain ⟨⟨r,j⟩,hr,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp inside
    change (j,l.1) = (i,v) at eq
    cases eq
    exact ⟨r,hr,List.mem_map_of_mem hl⟩
  · rintro ⟨r,hr,inside⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inside
    exact List.mem_flatMap.mpr ⟨(r,i),hr,List.mem_map_of_mem hl⟩

theorem split_row_iff {f : CNF Nat} {q : Clause Nat} : q ∈ split f ↔
    (∃ p ∈ f.zipIdx, q = body p) ∨ ∃ p ∈ sites f, ∃ b, q = wire b p := by
  simp only [split,List.mem_append,List.mem_map]
  constructor
  · rintro ((⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) | ⟨p,hp,rfl⟩)
    · exact .inl ⟨p,hp,rfl⟩
    · exact .inr ⟨p,hp,true,rfl⟩
    · exact .inr ⟨p,hp,false,rfl⟩
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,b,rfl⟩)
    · exact .inl (.inl ⟨p,hp,rfl⟩)
    · cases b
      · exact .inr ⟨p,hp,rfl⟩
      · exact .inl (.inr ⟨p,hp,rfl⟩)

def lift (a : Nat → Bool) (n : Nat) : Bool :=
  if n % 2 == 0 then a (n/2) else a ((n/2).unpair.2)

theorem lift_hub (a : Nat → Bool) (v : Nat) : lift a (hub v) = a v := by
  have even : hub v % 2 = 0 := by unfold hub; omega
  have half : hub v / 2 = v := by unfold hub; omega
  simp [lift,even,half]

theorem lift_copy (a : Nat → Bool) (i v : Nat) : lift a (copy i v) = a v := by
  have odd : copy i v % 2 = 1 := by unfold copy; omega
  have half : copy i v / 2 = Nat.pair i v := by unfold copy; omega
  simp [lift,odd,half,Nat.unpair_pair]

theorem wire_eval (a : Nat → Bool) (b : Bool) (p : Nat × Nat) :
    (wire b p).eval a = (if b then !a (hub p.2) || a (copy p.1 p.2) else !a (copy p.1 p.2) || a (hub p.2)) := by
  cases b <;> simp [wire,Clause.eval_cons,Literal.eval,Clause.eval_nil]

theorem body_eval_lift (a : Nat → Bool) (p : Clause Nat × Nat) : (body p).eval (lift a) = p.1.eval a := by
  rcases p with ⟨r,i⟩
  change Clause.eval (lift a) (r.map (copyLit i)) = Clause.eval a r
  induction r with
  | nil => rfl
  | cons l r ih => simp [Clause.eval_cons,Literal.eval,copyLit,lift_copy,ih]

theorem split_sat (f : CNF Nat) : (split f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    refine ⟨fun v => a (hub v),(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have row : (f[i],i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have represented : body (f[i],i) ∈ split f := split_row_iff.mpr (.inl ⟨_,row,rfl⟩)
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ represented)
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hl
    have seen : (i,old.1) ∈ sites f := site_iff.mpr ⟨_,row,List.mem_map_of_mem used⟩
    have directions (value : Bool) : (wire value (i,old.1)).eval a = true :=
      (CNF.eval_eq_true_iff ..).mp model _ (split_row_iff.mpr (.inr ⟨_,seen,value,rfl⟩))
    have equal : a (copy i old.1) = a (hub old.1) := by
      have incoming := directions true
      have outgoing := directions false
      rw [wire_eval] at incoming outgoing
      cases x : a (copy i old.1) <;> cases y : a (hub old.1) <;> simp_all
    exact (Clause.eval_eq_true_iff ..).mpr ⟨old,used,by simpa [copyLit,equal] using on⟩
  · rintro ⟨a,model⟩
    refine ⟨lift a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro q hq
    rcases split_row_iff.mp hq with ⟨⟨r,i⟩,row,rfl⟩ | ⟨⟨i,v⟩,site,b,rfl⟩
    · rw [body_eval_lift]
      exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_iff_getElem?.mpr ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp row⟩)
    · rw [wire_eval,lift_hub,lift_copy]
      cases b <;> cases a v <;> rfl

theorem split_width (f : CNF Nat) (well : f.IsExactThreeDistinct) {r : Clause Nat} (hr : r ∈ split f) :
    r.length = 3 ∨ r.length = 2 := by
  rcases split_row_iff.mp hr with ⟨⟨c,i⟩,hc,rfl⟩ | ⟨p,hp,b,rfl⟩
  · have mem : c ∈ f := List.mem_iff_getElem?.mpr ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp hc⟩
    exact .inl (by simpa [body] using (well c mem).1)
  · exact .inr (by cases b <;> rfl)

end CanonicalResidual.ChainMatching.Resources.Lifting.LiveDemand.Split
