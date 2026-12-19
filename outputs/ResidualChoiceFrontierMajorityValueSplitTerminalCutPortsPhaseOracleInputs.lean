import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsMixedBoundary
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsPhaseProbeTree

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Triple Source)

def star (root : Nat) (ns : Names) : Form := ns.map fun x => (x,root,root)

theorem star_source (root : Nat) (ns : Names) (a : Nat → Bool) :
    Source (star root ns) a ↔ ∀ x ∈ ns, a x = a root := by
  constructor
  · intro works x hx
    have row := works (x,root,root) (List.mem_map_of_mem hx)
    exact row.elim id id
  · rintro works r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact .inl (works x hx)

private theorem star_names {k root : Nat} {ns : Names} (center : root < k) (others : ∀ x ∈ ns, x < k) :
    ∀ r ∈ star root ns, ∀ x ∈ Pivot.rowNames r, x < k := by
  intro r hr v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  simp [Pivot.rowNames] at hv
  exact hv.elim (fun h => h ▸ others x hx) (fun h => h ▸ center)

def zeroBody (k : Nat) : Form := star 0 (List.range (k+1))

def reference {k : Nat} (w : Optional k) : Phase (k+1) := Fin.cons false w.val

private theorem reference_within {k : Nat} (w : Optional k) : Within (k+1) (cut (reference w)) := by
  apply cut_within
  · intro flat
    apply w.property
    funext i
    have eq := congrFun flat i.succ
    simpa [reference] using eq
  · intro flat
    have eq := congrFun flat 0
    simp [reference] at eq

def oneBody {k : Nat} (w : Optional k) : Form :=
  let slices := cut (reference w)
  star (slices.1.headD 0) slices.1 ++ star 0 slices.2

private theorem reference_head {k : Nat} (w : Optional k) :
    ((cut (reference w)).1.headD 0) ∈ (cut (reference w)).1 := by
  have live := (reference_within w).1
  cases h : (cut (reference w)).1 with
  | nil => exact (live h).elim
  | cons v t => simp

private theorem oneBody_names {k : Nat} (w : Optional k) :
    ∀ r ∈ oneBody w, ∀ x ∈ Pivot.rowNames r, x < k+1 := by
  have ready := (reference_within w).2.2
  have pos (x : Nat) (hx : x ∈ (cut (reference w)).1) : x < k+1 :=
    ready x (List.mem_append_left _ hx)
  have neg (x : Nat) (hx : x ∈ (cut (reference w)).2) : x < k+1 :=
    ready x (List.mem_append_right _ hx)
  intro r used x hx
  exact (List.mem_append.mp used).elim
    (fun h => star_names (pos _ (reference_head w)) pos r h x hx)
    (fun h => star_names (Nat.succ_pos _) neg r h x hx)

theorem zeroBody_represents (k : Nat) : Represents (zeroBody k) (Probes.zero : Optional k → Bool) := by
  intro a
  have low (x : Nat) (hx : x ∈ List.range (k+1)) : x < k+1 := List.mem_range.mp hx
  have names := star_names (Nat.succ_pos k) low
  change Interface (star 0 _) a ↔ _
  rw [all_visible_interface names,star_source]
  have equivalent : (∀ x ∈ List.range (k+1), lift a x = lift a 0) ↔ ∀ i, a i = a 0 := by
    constructor
    · intro h i
      have base : lift a (0 : Nat) = a 0 := lift_value a 0
      exact (lift_value a i).symm.trans ((h i.val (List.mem_range.mpr i.isLt)).trans base)
    · intro h x hx
      let i : Fin (k+1) := ⟨x,List.mem_range.mp hx⟩
      exact (lift_value a i).trans ((h i).trans (lift_value a 0).symm)
  rw [equivalent,← tail_zero_iff]
  classical
  by_cases flat : tailPhase a = (fun _ => false) <;> simp [relation,Probes.zero,flat]

private theorem xor_of_apart (x y : Bool) (apart : x ≠ y) : (x ^^ y) = true := by
  cases x <;> cases y <;> simp_all

theorem oneBody_table {k : Nat} (w : Optional k) (a : Phase (k+1)) :
    Source (oneBody w) (lift a) ↔ tailPhase a = (fun _ => false) ∨ tailPhase a = w.val := by
  let v := reference w
  have visible (x : Nat) (used : x ∈ (cut v).1 ++ (cut v).2) : x < k+1 := (reference_within w).2.2 x used
  let center : Fin (k+1) := ⟨(cut v).1.headD 0,visible _ (List.mem_append_left _ (reference_head w))⟩
  have centerTrue : v center = true := (cut_left v center).mp (reference_head w)
  have baseFalse : v 0 = false := by simp [v,reference]
  change Source (star center.val (cut v).1 ++ star 0 (cut v).2) (lift a) ↔ _
  rw [source_cat,star_source,star_source]
  constructor
  · rintro ⟨top,bot⟩
    have high (i : Fin (k+1)) (h : v i = true) : a i = a center :=
      (lift_value a i).symm.trans ((top i.val ((cut_left v i).mpr h)).trans (lift_value a center))
    have low (i : Fin (k+1)) (h : v i = false) : a i = a 0 :=
      (lift_value a i).symm.trans ((bot i.val ((cut_right v i).mpr h)).trans (lift_value a 0))
    by_cases centers : a center = a 0
    · apply Or.inl ((tail_zero_iff a).mpr ?_)
      intro i
      cases bit : v i
      · exact low i bit
      · exact (high i bit).trans centers
    · right
      funext i
      have asWritten : v i.succ = w.val i := by simp [v,reference]
      change (a i.succ ^^ a 0) = w.val i
      rw [← asWritten]
      cases bit : v i.succ
      · rw [low _ bit,Bool.xor_self]
      · rw [high _ bit,xor_of_apart _ _ centers]
  · intro options
    have sameOn (i j : Fin (k+1)) (matchBit : v i = v j) : a i = a j := by
      rcases options with flat | paired
      · exact ((tail_zero_iff a).mp flat i).trans (((tail_zero_iff a).mp flat j).symm)
      · have get (x : Fin (k+1)) : a x = (v x ^^ a 0) := by
          simpa only [paired,v,reference] using phase_value a x
        exact (get i).trans ((congrArg (fun b => b ^^ a 0) matchBit).trans (get j).symm)
    constructor
    · intro x hx
      let i : Fin (k+1) := ⟨x,visible _ (List.mem_append_left _ hx)⟩
      exact (lift_value a i).trans ((sameOn i center (((cut_left v i).mp hx).trans centerTrue.symm)).trans
        (lift_value a center).symm)
    · intro x hx
      let i : Fin (k+1) := ⟨x,visible _ (List.mem_append_right _ hx)⟩
      exact (lift_value a i).trans ((sameOn i 0 (((cut_right v i).mp hx).trans baseFalse.symm)).trans
        (lift_value a 0).symm)

theorem oneBody_represents {k : Nat} [DecidableEq (Optional k)] (w : Optional k) :
    Represents (oneBody w) (Probes.single w) := by
  intro p
  rw [all_visible_interface (oneBody_names w),oneBody_table]
  classical
  by_cases flat : tailPhase p = (fun _ => false)
  · simp [relation,flat]
  · simp [relation,flat,Probes.single,Subtype.ext_iff]

def bodyFor {k : Nat} (c : Option (Optional k)) : Form := c.elim (zeroBody k) oneBody

def bitsFor {k : Nat} [DecidableEq (Optional k)] (c : Option (Optional k)) : Optional k → Bool :=
  c.elim Probes.zero Probes.single

def queryFor {k : Nat} (c : Option (Optional k)) : Query :=
  withMixed (bodyFor c) (List.range (k+1)) (k+1)

theorem bodyFor_count {k : Nat} (c : Option (Optional k)) : (bodyFor c).length = k+1 := by
  cases c
  · simp [bodyFor,zeroBody,star]
  · simp [bodyFor,oneBody,star,cut_count]

theorem bodyFor_names {k : Nat} (c : Option (Optional k)) :
    ∀ r ∈ bodyFor c, ∀ x ∈ Pivot.rowNames r, x < k+1 := by
  cases c with
  | none => exact star_names (Nat.succ_pos _) (fun _ h => List.mem_range.mp h)
  | some w => exact oneBody_names w

theorem bodyFor_equalities {k : Nat} (c : Option (Optional k)) :
    ∀ r ∈ bodyFor c, r.2.1 = r.2.2 := by
  have inStar {r : Triple} {a : Nat} {xs : Names} (used : r ∈ star a xs) : r.2.1 = r.2.2 := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    rfl
  intro r used
  cases c
  · exact inStar used
  · exact (List.mem_append.mp used).elim inStar inStar

theorem bodyFor_represents {k : Nat} [DecidableEq (Optional k)] (c : Option (Optional k)) :
    Represents (bodyFor c) (bitsFor c) := by
  cases c
  · exact zeroBody_represents k
  · exact oneBody_represents _

theorem queryFor_exact {k : Nat} [DecidableEq (Optional k)] (c : Option (Optional k)) :
    Pinned (queryFor c) ↔ ∃ w, bitsFor c w = true :=
  represented_query_exact (Nat.le_refl _) (bodyFor_names c) (bodyFor_represents c)

theorem queryFor_count {k : Nat} (c : Option (Optional k)) :
    (queryFor c).1.length = k+1 + 2*max 1 k := by
  simp [queryFor,withMixed,bodyFor_count,mixedExterior_count, Nat.add_assoc]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
