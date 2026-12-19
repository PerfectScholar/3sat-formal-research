import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsCutBlocker

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Source complement_source)

abbrev Phase (k : Nat) := Fin k → Bool

def lift {k : Nat} (v : Phase k) (n : Nat) : Bool := if h : n < k then v ⟨n,h⟩ else false

theorem lift_value {k : Nat} (v : Phase k) (i : Fin k) : lift v i.val = v i := by simp [lift,i.isLt]

def opposite {k : Nat} (v : Phase k) : Phase k := fun i => !(v i)

theorem opposite_twice {k : Nat} (v : Phase k) : opposite (opposite v) = v := by
  funext i
  simp [opposite]

def cut {k : Nat} (v : Phase k) : Cut :=
  ((List.range k).filter (lift v),(List.range k).filter (fun x => !(lift v x)))

theorem cut_left {k : Nat} (v : Phase k) (i : Fin k) : i.val ∈ (cut v).1 ↔ v i = true := by
  simp [cut,lift_value,i.isLt]

theorem cut_right {k : Nat} (v : Phase k) (i : Fin k) : i.val ∈ (cut v).2 ↔ v i = false := by
  simp [cut,lift_value,i.isLt]

theorem cut_count {k : Nat} (v : Phase k) : (cut v).1.length+(cut v).2.length = k := by
  have h (ns : List Nat) :
      (ns.filter (lift v)).length+(ns.filter (fun x => !(lift v x))).length = ns.length := by
    induction ns with
    | nil => rfl
    | cons x tail ih =>
      cases bit : lift v x <;> simp [bit] <;> omega
  exact (h (List.range k)).trans List.length_range

theorem cut_within {k : Nat} {v : Phase k}
    (zero : v ≠ fun _ => false) (one : v ≠ fun _ => true) : Within k (cut v) := by
  refine ⟨?_,?_,?_⟩
  · intro empty
    apply zero
    funext i
    cases val : v i with
    | false => rfl
    | true =>
      have listed := (cut_left v i).mpr val
      rw [empty] at listed
      exact (List.not_mem_nil listed).elim
  · intro empty
    apply one
    funext i
    cases val : v i with
    | true => rfl
    | false =>
      have listed := (cut_right v i).mpr val
      rw [empty] at listed
      exact (List.not_mem_nil listed).elim
  · intro x hx
    exact (List.mem_append.mp hx).elim
      (fun a => List.mem_range.mp (List.mem_filter.mp a).1)
      (fun a => List.mem_range.mp (List.mem_filter.mp a).1)

private theorem eq_of_ne_same (a b c : Bool) (ab : a ≠ c) (bc : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem ne_is_opposite (a b : Bool) (diff : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem cross_excludes_one_pair {k : Nat} {v : Phase k}
    (scope : Within k (cut v)) (a : Phase k) :
    Cross (cut v) (lift a) ↔ a ≠ v ∧ a ≠ opposite v := by
  have cross_values {x y : Nat} (hx : x ∈ (cut v).1) (hy : y ∈ (cut v).2) :
      ∃ i j : Fin k, i.val = x ∧ j.val = y ∧ v i = true ∧ v j = false := by
    let i : Fin k := ⟨x,scope.2.2 x (List.mem_append_left _ hx)⟩
    let j : Fin k := ⟨y,scope.2.2 y (List.mem_append_right _ hy)⟩
    exact ⟨i,j,rfl,rfl,(cut_left v i).mp hx,(cut_right v j).mp hy⟩
  constructor
  · rintro ⟨x,hx,y,hy,same⟩
    obtain ⟨i,j,rfl,rfl,pos,neg⟩ := cross_values hx hy
    have color : a i = a j := by simpa only [lift_value] using same
    constructor
    · intro h
      rw [h,pos,neg] at color
      exact Bool.noConfusion color
    · intro h
      rw [h] at color
      simp [opposite,pos,neg] at color
  · rintro ⟨notSame,notOpposite⟩
    by_contra missing
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ scope.1
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ scope.2.1
    obtain ⟨i,j,_,_,pos,neg⟩ := cross_values hx hy
    have across (l r : Fin k) (lp : v l = true) (rn : v r = false) : a l ≠ a r := by
      intro same
      exact missing ⟨l.val,(cut_left v l).mpr lp,r.val,(cut_right v r).mpr rn,
        by simpa only [lift_value] using same⟩
    have positive (l : Fin k) (h : v l = true) : a l = a i :=
      eq_of_ne_same _ _ _ (across l j h neg) (across i j pos neg)
    have negative (r : Fin k) (h : v r = false) : a r = a j :=
      eq_of_ne_same _ _ _ (Ne.symm (across i r pos h)) (Ne.symm (across i j pos neg))
    have flips : a j = !(a i) := ne_is_opposite _ _ (across i j pos neg)
    cases bit : a i
    · apply notOpposite
      funext t
      cases vBit : v t
      · simpa [opposite,vBit,flips,bit] using negative t vBit
      · simpa [opposite,vBit,bit] using positive t vBit
    · apply notSame
      funext t
      cases vBit : v t
      · simpa [vBit,flips,bit] using negative t vBit
      · simpa [vBit,bit] using positive t vBit

def Interface {k : Nat} (f : Form) (a : Phase k) : Prop := Extends f k (lift a)

theorem interface_constants (f : Form) (k : Nat) (b : Bool) :
    Interface f (fun _ : Fin k => b) :=
  ⟨fun _ => b,fun _ _ => .inl rfl,fun x hx => by simp [lift,hx]⟩

theorem interface_opposite {k : Nat} (f : Form) (v : Phase k) :
    Interface f (opposite v) ↔ Interface f v := by
  have flip (a : Phase k) : Interface f a → Interface f (opposite a) := by
    rintro ⟨b,model,keep⟩
    refine ⟨fun n => !(b n),complement_source model,?_⟩
    intro n hn
    simpa [lift,opposite,hn] using congrArg Bool.not (keep n hn)
  exact ⟨fun h => opposite_twice v ▸ flip (opposite v) h,flip v⟩

/-- Compile an explicit list of rejected phases whose complements are also rejected. -/
def compile {k : Nat} (rejected : List (Phase k)) : Form := blocks k (rejected.map cut)

theorem compile_count {k : Nat} (rejected : List (Phase k)) :
    (compile rejected).length ≤ k*rejected.length := by
  have sum : ((rejected.map cut).map fun c => c.1.length+c.2.length).sum = k*rejected.length := by
    induction rejected with
    | nil => simp
    | cons v rest ih =>
      simp only [List.map_cons,List.sum_cons,cut_count,List.length_cons]
      rw [ih,Nat.mul_succ,Nat.add_comm]
  exact (blocks_count k (rejected.map cut)).trans_eq sum

theorem compile_exact {k : Nat} {rejected : List (Phase k)}
    (proper : ∀ v ∈ rejected, v ≠ (fun _ => false) ∧ v ≠ (fun _ => true)) (a : Phase k) :
    Interface (compile rejected) a ↔ ∀ v ∈ rejected, a ≠ v ∧ a ≠ opposite v := by
  have bounds (c : Cut) (used : c ∈ rejected.map cut) : Within k c := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact cut_within (proper v hv).1 (proper v hv).2
  rw [Interface,compile,blocks_exact _ _ _ bounds]
  constructor
  · intro model v hv
    have live : cut v ∈ rejected.map cut := List.mem_map_of_mem hv
    exact (cross_excludes_one_pair (bounds _ live) a).mp (model _ live)
  · intro phase c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact (cross_excludes_one_pair (bounds _ hc) a).mpr (phase v hv)

/-- Use only rejected phases with a false bit at the chosen boundary position. -/
noncomputable def rejectedAt {k : Nat} (anchor : Fin k) (accepts : Phase k → Bool) : List (Phase k) :=
  ((Finset.univ : Finset (Phase k)).filter fun v => v anchor = false ∧ accepts v = false).toList

theorem rejectedAt_exact {k : Nat} {anchor : Fin k} {accepts : Phase k → Bool} {v : Phase k} :
    v ∈ rejectedAt anchor accepts ↔ v anchor = false ∧ accepts v = false := by
  classical
  simp [rejectedAt]

theorem all_interfaces {k : Nat} (anchor : Fin k) (accepts : Phase k → Bool)
    (zero : accepts (fun _ => false) = true) (one : accepts (fun _ => true) = true)
    (symm : ∀ v, accepts (opposite v) = accepts v) :
    ∀ a, Interface (compile (rejectedAt anchor accepts)) a ↔ accepts a = true := by
  classical
  have proper (v : Phase k) (used : v ∈ rejectedAt anchor accepts) :
      v ≠ (fun _ => false) ∧ v ≠ (fun _ => true) := by
    have no := (rejectedAt_exact.mp used).2
    exact ⟨fun h => Bool.noConfusion (zero.symm.trans (h ▸ no)),
      fun h => Bool.noConfusion (one.symm.trans (h ▸ no))⟩
  intro a
  rw [compile_exact proper]
  constructor
  · intro ready
    cases permitted : accepts a
    · exfalso
      cases bit : a anchor
      · have used : a ∈ rejectedAt anchor accepts := rejectedAt_exact.mpr ⟨bit,permitted⟩
        exact (ready a used).1 rfl
      · have used : opposite a ∈ rejectedAt anchor accepts := rejectedAt_exact.mpr
          ⟨by simp [opposite,bit],(symm a).trans permitted⟩
        exact (ready (opposite a) used).2 (opposite_twice a).symm
    · rfl
  · intro good v used
    have no := (rejectedAt_exact.mp used).2
    exact ⟨fun h => Bool.noConfusion (good.symm.trans (h.symm ▸ no)),
      fun h => Bool.noConfusion (good.symm.trans (h.symm ▸ ((symm v).trans no)))⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
