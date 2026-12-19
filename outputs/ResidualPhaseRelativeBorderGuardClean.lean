import ResidualPhaseRelativeBorderGuardFamily

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Obstruction (mem_repeated row_group binary_width absorb_keeps)
open HullSplit (row repeated)

set_option maxHeartbeats 1200000

theorem binary_exact (n : Nat) : HornHull.binaryPart (padded n) = gates n := by
  have wide {g : CNF Nat} (large : ∀ r ∈ g, r.length = 3) : g.filter HornHull.isBinary = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨seen,small⟩ := List.mem_filter.mp hr
    have cap : r.length ≤ 2 := of_decide_eq_true small
    rw [large r seen] at cap
    omega
  have keep : (gates n).filter HornHull.isBinary = gates n := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨h,hh,b,rfl⟩ := mem_gates.mp hr
    rfl
  have noBase : (repeated n).filter HornHull.isBinary = [] := wide fun r hr => by
    obtain ⟨i,_,b,rfl⟩ := mem_repeated.mp hr
    rfl
  have noLink : (links n).filter HornHull.isBinary = [] := wide fun r hr => by
    obtain ⟨h,_,u,_,v,_,_,_,_,rfl⟩ := mem_links.mp hr
    rfl
  simp only [HornHull.binaryPart,padded,base,List.filter_append,noBase,keep,noLink,List.nil_append,List.append_nil]

theorem absorb_exact_base (n : Nat) : HornHull.absorb (padded n) = base n := by
  let keep (r : Clause Nat) := HornHull.isBinary r || !JointPivot.implies (HornHull.binaryPart (padded n),[r])
  change (base n ++ links n).filter keep = base n
  rw [List.filter_append]
  have core : (base n).filter keep = base n := by
    apply List.filter_eq_self.mpr
    intro r hr
    rcases List.mem_append.mp hr with old | gate
    · obtain ⟨i,hi,b,rfl⟩ := mem_repeated.mp old
      let a (v : Nat) := if v ∈ guards n then true else !b
      have sat : (HornHull.binaryPart (padded n)).eval a = true := by
        rw [binary_exact]
        apply (CNF.eval_eq_true_iff ..).mpr
        intro c hc
        obtain ⟨v,hv,t,rfl⟩ := mem_gates.mp hc
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),List.mem_cons_self,by simp [a,hv]⟩
      have no : (row i b).eval a = false := by
        apply Bool.eq_false_of_not_eq_true
        intro yes
        obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
        have off : l.1 ∉ guards n := fun h => guard_away h hi (row_group hl)
        have same : l.2 = b := by
          simp only [row,List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl | rfl | rfl <;> rfl
        simp only [a,off,ite_false,same] at bit
        cases b <;> contradiction
      have used : row i b ∈ padded n := List.mem_append_left _ hr
      exact (List.mem_filter.mp (absorb_keeps used sat no)).2
    · obtain ⟨h,hg,b,rfl⟩ := mem_gates.mp gate
      rfl
  have gone : (links n).filter keep = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨orig,accepted⟩ := List.mem_filter.mp hr
    obtain ⟨h,hg,u,hu,v,hv,uh,vh,vu,rfl⟩ := mem_links.mp orig
    have implication : JointPivot.implies (HornHull.binaryPart (padded n),[link h u v]) = true := by
      apply (JointPivot.implies_spec _ _ (binary_width _)).mpr
      intro a model
      rw [binary_exact] at model
      have yes := gates_force (mem_gates.mpr ⟨h,hg,true,rfl⟩) (mem_gates.mpr ⟨h,hg,false,rfl⟩) model
      exact (CNF.eval_eq_true_iff ..).mpr fun c hc => by
        obtain rfl := List.mem_singleton.mp hc
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(h,true),List.mem_cons_self,yes⟩
    change (HornHull.isBinary (link h u v) || !JointPivot.implies (HornHull.binaryPart (padded n),[link h u v])) = true at accepted
    rw [implication] at accepted
    contradiction
  rw [core,gone,List.append_nil]

private def group (n v : Nat) : Nat := if v < 3*n then v/3 else n

private theorem old_group {n i : Nat} (small : i<n) {b : Bool} {l : Literal Nat} (used : l∈row i b) :
    group n l.1 = i := by
  have h := row_group used
  unfold group
  split <;> omega

private theorem core_group {n : Nat} {r : Clause Nat} (used : r∈base n) {l t : Literal Nat} (left : l∈r) (right : t∈r) :
    group n l.1 = group n t.1 := by
  rcases List.mem_append.mp used with old | gate
  · obtain ⟨i,hi,b,rfl⟩ := mem_repeated.mp old
    exact (old_group hi left).trans (old_group hi right).symm
  · obtain ⟨h,hg,b,rfl⟩ := mem_gates.mp gate
    have lower := (mem_guards.mp hg).1
    have common {s : Literal Nat} (hs : s ∈ gateRow n h b) : group n s.1 = n := by
      simp only [gateRow,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl <;> dsimp [group,witness] <;> split <;> omega
    exact (common left).trans (common right).symm

private theorem separation_model (n i : Nat) :
    (Component.links (base n)).eval (fun v => decide (group n v = i)) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c present
  obtain ⟨r,hr,linkOf⟩ := List.mem_flatMap.mp present
  cases r with
  | nil => contradiction
  | cons first rest =>
    obtain ⟨l,hl,same⟩ := List.mem_flatMap.mp linkOf
    have eq := core_group hr (l := first) (t := l) List.mem_cons_self (List.mem_cons_of_mem _ hl)
    have yes := (Component.equalityRows_eval first.1 l.1 (fun v => decide (group n v = i))).mpr (by simp [eq])
    exact (CNF.eval_eq_true_iff ..).mp yes c same

private theorem same_zone {n u v : Nat} (used : v ∈ Component.zone (base n) (Component.links (base n)) u) :
    group n v = group n u := by
  have eq := (Component.zone_mem.mp used).2 _ (separation_model n (group n u))
  exact of_decide_eq_true (eq.symm.trans (by simp))

private theorem base_width (n : Nat) : ∀ r ∈ base n, r.length ≤ 3 :=
  fun r hr => (unique_width n r (List.mem_append_left _ hr)).1

private theorem wide_base {n : Nat} {r : Clause Nat} (used : r∈base n) (wide : 2<r.length) :
    ∃ i<n, ∃ b, r = row i b := by
  rcases List.mem_append.mp used with old | gate
  · exact mem_repeated.mp old
  · obtain ⟨h,hg,b,rfl⟩ := mem_gates.mp gate
    contradiction

theorem base_solved (n : Nat) : HullSplit.solve (base n) = some true := by
  have pending := HullSplit.solve_total_of_hits (base_width n) (f := base n) (by
    intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
    by_cases any : ∃ r ∈ TwoTerminal.localRows (base n) (Component.zone (base n) (Component.links (base n)) u), 2 < r.length
    · obtain ⟨r,hr,wide⟩ := any
      obtain ⟨original,l,hl,hZone⟩ := TwoTerminal.mem_local.mp hr
      obtain ⟨i,hi,b,rfl⟩ := wide_base original wide
      have thisIndex : group n u = i := (same_zone hZone).symm.trans (old_group hi hl)
      have hits : (3*i,b) ∈ row i b := List.mem_cons_self
      refine ⟨3*i,Component.zone_holds_row original hl hits hZone,?_⟩
      intro c hc need
      obtain ⟨src,t,ht,whereT⟩ := TwoTerminal.mem_local.mp hc
      obtain ⟨j,hj,e,rfl⟩ := wide_base src need
      have groupEq := (old_group hj ht).symm.trans ((same_zone whereT).trans thisIndex)
      subst j
      exact ⟨(3*i,e),List.mem_cons_self,rfl⟩
    · exact ⟨u,Component.zone_seed hu,fun r hr size => False.elim (any ⟨r,hr,size⟩)⟩)
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp pending
  obtain ⟨a,model⟩ := padded_sat n
  have sat : (base n).Satisfiable := ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_append_left _ hr)⟩
  have yes := (HullSplit.solve_exact hit).mpr sat
  simpa only [yes] using hit

def clean (f : CNF Nat) : CNF Nat := HornHull.absorb (Obstruction.strip f)

theorem binaryPart_absorb (f : CNF Nat) : HornHull.binaryPart (HornHull.absorb f) = HornHull.binaryPart f := by
  change (f.filter (fun r => HornHull.isBinary r || !JointPivot.implies (HornHull.binaryPart f,[r]))).filter
    HornHull.isBinary = f.filter HornHull.isBinary
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  cases HornHull.isBinary r <;> simp

theorem absorb_idempotent (f : CNF Nat) : HornHull.absorb (HornHull.absorb f) = HornHull.absorb f := by
  change (HornHull.absorb f).filter
    (fun r => HornHull.isBinary r || !JointPivot.implies (HornHull.binaryPart (HornHull.absorb f),[r])) = HornHull.absorb f
  rw [binaryPart_absorb]
  unfold HornHull.absorb
  simp only [List.filter_filter,Bool.and_self]

theorem clean_idempotent (f : CNF Nat) : clean (clean f) = clean f := by
  have stripped : Obstruction.strip (clean f) = clean f := by
    apply List.filter_eq_self.mpr
    intro r hr
    have once : r ∈ Obstruction.strip f := (List.mem_filter.mp hr).1
    exact (List.mem_filter.mp once).2
  change HornHull.absorb (Obstruction.strip (clean f)) = clean f
  rw [stripped]
  exact absorb_idempotent (Obstruction.strip f)

theorem clean_eval (f : CNF Nat) (a : Nat → Bool) : (clean f).eval a = f.eval a :=
  (HornHull.absorb_exact _ a).trans (Obstruction.strip_eval f a)

theorem clean_size (f : CNF Nat) : Minimum.bits (clean f) ≤ Minimum.bits f :=
  (BinaryBasis.sublist_encoding (show (clean f).Sublist (Obstruction.strip f) from List.filter_sublist)).trans
    (Obstruction.strip_size f)

theorem clean_poly : ComputableInPolyTime clean encCNF encCNF := HornHull.absorb_poly.comp Obstruction.strip_poly

def solveClean (f : CNF Nat) : Option Bool :=
  let g := clean f
  (HullSplit.solve g).orElse (fun _ => Pool.solveAfterSearch g)

theorem solveClean_exact {f : CNF Nat} {b : Bool} (hit : solveClean f = some b) : b = true ↔ f.Satisfiable := by
  have eq : (clean f).Satisfiable ↔ f.Satisfiable := exists_congr fun a => by rw [clean_eval]
  change (HullSplit.solve (clean f)).orElse (fun _ => Pool.solveAfterSearch (clean f)) = some b at hit
  cases h : HullSplit.solve (clean f) with
  | none => exact (Pool.solveAfterSearch_exact (by simpa [h] using hit)).trans eq
  | some v => exact (HullSplit.solve_exact (h.trans (by simpa [h] using hit))).trans eq

theorem solveClean_accepts (n : Nat) : solveClean (padded n) = some true := by
  simp [solveClean,clean,strip_fixed,absorb_exact_base,base_solved]

theorem solveClean_poly : ComputableInPolyTime solveClean encCNF (encOption encBool) := by
  have solve := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) HullSplit.solve_poly
    Pool.solveAfterSearch_poly ((optionSome encBool).comp (snd encCNF encBool))
  apply (solve.comp clean_poly).of_enc_eq
  intro f
  change (encOption encBool) ((HullSplit.solve (clean f)).orElse fun _ => Pool.solveAfterSearch (clean f)) =
    (encOption encBool) ((HullSplit.solve (clean f)).elim (Pool.solveAfterSearch (clean f)) some)
  cases HullSplit.solve (clean f) <;> rfl

end CanonicalResidual.ProjectionWidth.RelativeBorder.GuardObstruction
