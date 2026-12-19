import ResidualCoverageJoinEntry
import ResidualBalancedComponents

/-! Two disjoint crossings survive every single-variable assignment. -/
namespace CanonicalResidual.CoverageJoin

open Finset Cslib.Logic.PL Phase Separator

def bridgeTwo : Row := {(4,true),(5,true),(7,true)}

def double (g : Key) : Key := joined g ∪ {bridgeTwo}

theorem split_live (f : Key) {v : Nat} (small : v < 18) : v ∈ vars (SplitSigns.split f) := by
  rw [SplitSigns.same_names]
  exact Separator.range_in_base f (Finset.mem_range.mpr small)

theorem vars_double (f : Key) : vars (double (SplitSigns.split f)) = vars (joined (SplitSigns.split f)) := by
  let g := SplitSigns.split f
  have names : vars ({bridgeTwo} : Key) = {4,5,7} := by decide
  rw [double,vars_union,names,Finset.union_eq_left]
  rw [vars_joined g (split_live f (by decide)) (split_live f (by decide))]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨2,split_live f (by decide),rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨2,split_live f (by decide),rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨3,split_live f (by decide),rfl⟩)

theorem double_sat (f : Key) : Sat (double (SplitSigns.split f)) ↔ Sat f := by
  constructor
  · rintro ⟨a,h⟩
    exact (joined_split_sat f).mp ⟨a,fun r hr => h r (Finset.mem_union_left _ hr)⟩
  · intro sat
    obtain ⟨a,h,phase⟩ := split_at_phase f sat
    refine ⟨fun v => a (v/2),?_⟩
    intro r hr
    change r ∈ joined (SplitSigns.split f) ∪ {bridgeTwo} at hr
    rcases Finset.mem_union.mp hr with old | extra
    · exact joined_holds h (phase (0,true) (by decide)) r old
    · obtain rfl := Finset.mem_singleton.mp extra
      exact ⟨(4,true),by decide,phase (2,true) (by decide)⟩

private theorem kept_row {g : Key} {row : Row} {v : Nat} {b : Bool} (seen : row ∈ g)
    (away : ∀ l ∈ row, l.1 ≠ v) : row ∈ restrict g v b :=
  mem_restrict.mpr ⟨row,seen,fun hit => away (v,b) hit rfl,Finset.filter_true_of_mem away⟩

private theorem restrict_mono {g h : Key} (sub : g ⊆ h) (v : Nat) (b : Bool) :
    restrict g v b ⊆ restrict h v b := by
  intro r found
  obtain ⟨row,used,notHit,e⟩ := mem_restrict.mp found
  exact mem_restrict.mpr ⟨row,sub used,notHit,e⟩

private theorem remaining_wire {g : Key} {a b v : Nat} {s bit : Bool}
    (wire : SignedBroadcast g a b s) (va : v ≠ a) (vb : v ≠ b)
    (many : 2 < ((vars g).erase v).card) :
    vars (restrict g v bit) = (vars g).erase v ∧ SignedBroadcast (restrict g v bit) a b s := by
  have untouched {w : Nat} (live : w ∈ (vars g).erase v) (wa : w ≠ a) (wb : w ≠ b) :
      busRow a b w s ∈ restrict g v bit := by
    obtain ⟨wv,h⟩ := Finset.mem_erase.mp live
    apply kept_row (wire.2.2.2 w h wa wb)
    intro l seen
    simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at seen
    rcases seen with rfl | rfl | rfl
    · exact va.symm
    · exact vb.symm
    · exact wv
  have two : ({a,b} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨w,wLive,wAway⟩ := Finset.exists_mem_notMem_of_card_lt_card (two.trans_lt many)
  have near := untouched wLive (fun e => wAway (Finset.mem_insert.mpr (Or.inl e)))
    (fun e => wAway (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e))))
  have aLive : a ∈ vars (restrict g v bit) := mem_vars.mpr ⟨_,near,true,by simp [busRow]⟩
  have bLive : b ∈ vars (restrict g v bit) := mem_vars.mpr ⟨_,near,true,by simp [busRow]⟩
  have names : vars (restrict g v bit) = (vars g).erase v := by
    apply Finset.Subset.antisymm (vars_restrict_subset g v bit)
    intro x live
    by_cases first : x = a
    · exact first.symm ▸ aLive
    by_cases second : x = b
    · exact second.symm ▸ bLive
    exact mem_vars.mpr ⟨_,untouched live first second,s,by simp [busRow]⟩
  refine ⟨names,wire.1,aLive,bLive,?_⟩
  intro x live xa xb
  exact untouched (names ▸ live) xa xb

private theorem pair_avoids (e : Nat ↪ Nat) (v : Nat) :
    ∃ i : Fin 3, v ≠ e (SplitSigns.lo true i) ∧ v ≠ e (SplitSigns.hi true i) := by
  by_cases first : v ≠ e 0 ∧ v ≠ e 9
  · exact ⟨0,first⟩
  · have hit : v = e 0 ∨ v = e 9 := by
      by_cases onZero : v = e 0
      · exact Or.inl onZero
      · apply Or.inr
        by_contra onNine
        exact first ⟨onZero,onNine⟩
    have second : v ≠ e 2 ∧ v ≠ e 11 := by
      constructor <;> intro clash
      all_goals rcases hit with h | h
      all_goals have eq := e.injective (h.symm.trans clash); omega
    exact ⟨1,second⟩

private theorem copy_after (f : Key) (e : Nat ↪ Nat) (v : Nat) (bit : Bool) :
    let g := rename e (SplitSigns.split f)
    vars (restrict g v bit) = (vars g).erase v ∧
      ∃ a b, SignedBroadcast (restrict g v bit) a b true := by
  let g := rename e (SplitSigns.split f)
  have base : 18 ≤ (vars g).card := by rw [vars_rename,Finset.card_map]; exact SplitSigns.large f
  have many : 2 < ((vars g).erase v).card := by
    by_cases present : v ∈ vars g
    · rw [Finset.card_erase_of_mem present]; omega
    · simpa [Finset.erase_eq_of_notMem present] using (show 2 < (vars g).card by omega)
  obtain ⟨i,va,vb⟩ := pair_avoids e v
  obtain ⟨names,wire⟩ := remaining_wire (bit := bit)
    (rename_broadcast e (SplitSigns.has_broadcast f true i)) va vb many
  exact ⟨names,_,_,wire⟩

private theorem link_after (f : Key) (v : Nat) (bit : Bool) :
    let g := SplitSigns.split f
    ∃ (row : Row) (p q : Literal Nat), row ∈ restrict (double g) v bit ∧ p ∈ row ∧ q ∈ row ∧
      p.1 ∈ vars (restrict (rename even g) v bit) ∧ q.1 ∈ vars (restrict (rename odd g) v bit) := by
  let g := SplitSigns.split f
  have leftNames := (copy_after f even v bit).1
  have rightNames := (copy_after f odd v bit).1
  have evenLive (n : Nat) (small : n < 18) : even n ∈ vars (rename even g) := by
    rw [vars_rename]
    exact Finset.mem_map.mpr ⟨n,split_live f small,rfl⟩
  have oddLive (n : Nat) (small : n < 18) : odd n ∈ vars (rename odd g) := by
    rw [vars_rename]
    exact Finset.mem_map.mpr ⟨n,split_live f small,rfl⟩
  have old : bridge ∈ double g := Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have new : bridgeTwo ∈ double g := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  by_cases first : v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 3
  · have away : ∀ l ∈ bridge, l.1 ≠ v := by
      intro l hl
      simp only [bridge,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact first.1.symm
      · exact first.2.1.symm
      · exact first.2.2.symm
    refine ⟨bridge,(0,true),(1,true),kept_row old away,by decide,by decide,?_,?_⟩
    · exact leftNames.symm ▸ Finset.mem_erase.mpr ⟨first.1.symm,evenLive 0 (by decide)⟩
    · exact rightNames.symm ▸ Finset.mem_erase.mpr ⟨first.2.1.symm,oddLive 0 (by decide)⟩
  · have second : v ≠ 4 ∧ v ≠ 5 ∧ v ≠ 7 := by omega
    have away : ∀ l ∈ bridgeTwo, l.1 ≠ v := by
      intro l hl
      simp only [bridgeTwo,Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact second.1.symm
      · exact second.2.1.symm
      · exact second.2.2.symm
    refine ⟨bridgeTwo,(4,true),(5,true),kept_row new away,by decide,by decide,?_,?_⟩
    · exact leftNames.symm ▸ Finset.mem_erase.mpr ⟨second.1.symm,evenLive 2 (by decide)⟩
    · exact rightNames.symm ▸ Finset.mem_erase.mpr ⟨second.2.1.symm,oddLive 2 (by decide)⟩

theorem double_restriction (f : Key) (v : Nat) (bit : Bool) :
    let whole := double (SplitSigns.split f)
    let child := restrict whole v bit
    vars child = (vars whole).erase v ∧ Components.blocks child = {vars child} := by
  let g := SplitSigns.split f
  let whole := double g
  let child := restrict whole v bit
  let l := restrict (rename even g) v bit
  let r := restrict (rename odd g) v bit
  obtain ⟨lNames,a,b,L⟩ := copy_after f even v bit
  obtain ⟨rNames,c,d,R⟩ := copy_after f odd v bit
  have left : l ⊆ child := restrict_mono (Finset.subset_union_left.trans Finset.subset_union_left) v bit
  have right : r ⊆ child := restrict_mono
    (fun _ member => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ member))) v bit
  have sides : vars whole = vars (rename even g) ∪ vars (rename odd g) := by
    change vars (double g) = _
    rw [vars_double f,vars_joined g (split_live f (by decide)) (split_live f (by decide)),vars_rename,vars_rename]
  have names : (vars whole).erase v = vars l ∪ vars r := by
    rw [sides,lNames,rNames]
    ext x
    simp only [Finset.mem_erase,Finset.mem_union]
    tauto
  have childNames : vars child = (vars whole).erase v := by
    apply Finset.Subset.antisymm (vars_restrict_subset whole v bit)
    rw [names]
    exact Finset.union_subset (vars_mono left) (vars_mono right)
  have each (e : Nat ↪ Nat) : 2 < ((vars (rename e g)).erase v).card := by
    have upper : 18 ≤ (vars (rename e g)).card := by rw [vars_rename,Finset.card_map]; exact SplitSigns.large f
    by_cases present : v ∈ vars (rename e g)
    · rw [Finset.card_erase_of_mem present]; omega
    · rw [Finset.erase_eq_of_notMem present]; omega
  obtain ⟨row,p,q,hp,hL,hR,pLive,qLive⟩ := link_after f v bit
  exact ⟨childNames,one_component_of_link left right (childNames.trans names) L R
    (by rw [lNames]; exact each even) (by rw [rNames]; exact each odd) hp hL hR pLive qLive⟩

theorem double_no_balanced (f : Key) : BalancedComponents.choose (double (SplitSigns.split f)) = none := by
  let whole := double (SplitSigns.split f)
  apply List.find?_eq_none.mpr
  intro v listed
  have live : v ∈ vars whole := (Finset.mem_sort _).mp listed
  intro checked
  have balanced : BalancedComponents.Balanced whole v := of_decide_eq_true checked
  have left : rename even (SplitSigns.split f) ⊆ whole :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have n : 18 ≤ (vars whole).card := by
    have le := Finset.card_le_card (vars_mono left)
    rw [vars_rename,Finset.card_map] at le
    exact (SplitSigns.large f).trans le
  have result : vars (restrict whole v false) = (vars whole).erase v ∧
      Components.blocks (restrict whole v false) = {vars (restrict whole v false)} :=
    double_restriction f v false
  have branch := balanced false (vars (restrict whole v false))
    (result.2.symm ▸ Finset.mem_singleton_self _)
  rw [result.1,Finset.card_erase_of_mem live] at branch
  omega

theorem double_component (f : Key) :
    Components.blocks (double (SplitSigns.split f)) = {vars (double (SplitSigns.split f))} := by
  let g := SplitSigns.split f
  let full := double g
  have left : rename even g ⊆ full := Finset.subset_union_left.trans Finset.subset_union_left
  have right : rename odd g ⊆ full := fun _ member =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ member))
  have zone : vars full = vars (rename even g) ∪ vars (rename odd g) := by
    change vars (double g) = _
    rw [vars_double f,vars_joined g (split_live f (by decide)) (split_live f (by decide)),vars_rename,vars_rename]
  have wire := SplitSigns.has_broadcast f true 0
  have many : 2 < (vars g).card := by
    have h : 18 ≤ (vars g).card := SplitSigns.large f
    omega
  have found : bridge ∈ full := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have locL : 0 ∈ vars (rename even g) := by
    rw [vars_rename]
    exact Finset.mem_map.mpr ⟨0,split_live f (by decide),rfl⟩
  have locR : 1 ∈ vars (rename odd g) := by
    rw [vars_rename]
    exact Finset.mem_map.mpr ⟨0,split_live f (by decide),rfl⟩
  exact one_component_of_link left right zone (rename_broadcast even wire) (rename_broadcast odd wire)
    (by simpa [vars_rename] using many) (by simpa [vars_rename] using many) found
    (p := (0,true)) (q := (1,true)) (by decide) (by decide) locL locR

private def footprint : Finset Nat := {0,1,3,4,5,7}

private theorem double_scoped (f : Key) :
    CoverageMask.Scoped (double (SplitSigns.split f)) ((vars (SplitSigns.split f)).map even)
      ((vars (SplitSigns.split f)).map odd) footprint := by
  intro r hr
  change r ∈ joined (SplitSigns.split f) ∪ {bridgeTwo} at hr
  rcases Finset.mem_union.mp hr with old | link
  · rcases scoped_joined _ r old with l | r | old
    · exact Or.inl l
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (old.trans (by decide : ({0,1,3} : Finset Nat) ⊆ footprint)))
  · obtain rfl := Finset.mem_singleton.mp link
    exact Or.inr (Or.inr (by decide))

private theorem degree_log (n : Nat) (large : 18 ≤ n) : 2*n+1 < 2^(n-8) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 18+k.succ-8 = (18+k-8)+1 by omega,pow_succ]
    omega

private theorem double_large (f : Key) :
    let g := SplitSigns.split f
    let full := double g
    TailCoverage.cap full + footprint.card + 2 < (vars full ∩ (vars g).map even).card ∧
    TailCoverage.cap full + footprint.card + 2 < (vars full ∩ (vars g).map odd).card := by
  let g := SplitSigns.split f
  let full := double g
  change TailCoverage.cap full + footprint.card + 2 < (vars full ∩ (vars g).map even).card ∧
    TailCoverage.cap full + footprint.card + 2 < (vars full ∩ (vars g).map odd).card
  have zero : 0 ∈ vars g := split_live f (by decide)
  have one : 1 ∈ vars g := split_live f (by decide)
  have many : 18 ≤ (vars g).card := SplitSigns.large f
  have bound : 2^TailCoverage.cap full ≤ 2*(vars g).card+1 := by
    rw [TailCoverage.cap,vars_double f,vars_joined_card g zero one]
    exact Nat.log2_self_le (by omega)
  have log : TailCoverage.cap full + 8 < (vars g).card := by
    have strict := degree_log _ many
    by_contra failed
    have large : (vars g).card-8 ≤ TailCoverage.cap full := by omega
    have cont := Nat.pow_le_pow_right (by decide : 0 < 2) large
    omega
  have fp : footprint.card = 6 := by decide
  have union : vars full = (vars g).map even ∪ (vars g).map odd :=
    (vars_double f).trans (vars_joined g zero one)
  constructor
  · rw [Finset.inter_eq_right.mpr (by rw [union]; exact Finset.subset_union_left),Finset.card_map]
    omega
  · rw [Finset.inter_eq_right.mpr (by rw [union]; exact Finset.subset_union_right),Finset.card_map]
    omega

theorem double_masks (f : Key) :
    let full := double (SplitSigns.split f)
    (∀ p ∈ TailCoverage.pairs full, TailCoverage.query (TailCoverage.cap full) full p = none) ∧
      ∀ s, SignedPlan.edges full s = ∅ := by
  let g := SplitSigns.split f
  let full := double g
  have union : vars full = (vars g).map even ∪ (vars g).map odd :=
    (vars_double f).trans (vars_joined g (split_live f (by decide)) (split_live f (by decide)))
  obtain ⟨L,R⟩ := double_large f
  constructor
  · intro p present
    exact CoverageMask.skip full p _ _ _ (even_odd_disjoint g) (double_scoped f) union.le
      (Finset.mem_product.mp (Finset.mem_filter.mp present).1).1 L R
  · exact CoverageMask.no_signed _ _ _ _ (even_odd_disjoint g) (double_scoped f) union.le L R

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.double_restriction
#print axioms CanonicalResidual.CoverageJoin.double_no_balanced
#print axioms CanonicalResidual.CoverageJoin.double_masks
