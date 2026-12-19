import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitTerminalSpines

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

set_option maxHeartbeats 1700000

inductive UnitTerm where
  | square (v : Nat)
  | product (u v : Nat) (negative : Bool)

def UnitTerm.name : UnitTerm → Bool → Nat
  | .square v, _ => v
  | .product u v _, right => if right then v else u

def UnitTerm.read : UnitTerm → Int → Int → Int
  | .square _, a, _ => a^2
  | .product _ _ neg, a, b => if neg then -(a*b) else a*b

def unitTerms (m : Model) : List UnitTerm :=
  (m.1.flatMap fun d => List.replicate d.2.natAbs (.square d.1)) ++
    m.2.flatMap fun r => List.replicate r.2.natAbs (.product r.1.1 r.1.2 (decide (r.2 < 0)))

def port {n : Nat} (i : Fin n) (right : Bool) : Fin (2*n) :=
  ⟨2*i.val+(if right then 1 else 0),by
    have hi := i.isLt
    cases right
    · change 2*i.val+0 < 2*n
      omega
    · change 2*i.val+1 < 2*n
      omega⟩

def termLabel (ts : List UnitTerm) (p : Fin (2*ts.length)) : Nat :=
  let i : Fin ts.length := ⟨p.val/2,by have := p.isLt; omega⟩
  ts[i.val].name (p.val%2 == 1)

theorem label_at_port (ts : List UnitTerm) (i : Fin ts.length) (right : Bool) :
    termLabel ts (port i right) = ts[i.val].name right := by
  have index : (port i right).val/2 = i.val := by
    cases right
    · change (2*i.val+0)/2 = i.val
      omega
    · change (2*i.val+1)/2 = i.val
      omega
  have lane : ((port i right).val%2 == 1) = right := by cases right <;> simp [port]
  let j : Fin ts.length := ⟨(port i right).val/2,by have := (port i right).isLt; omega⟩
  have same : j = i := Fin.ext index
  change ts[j.val].name ((port i right).val%2 == 1) = ts[i.val].name right
  rw [lane]
  exact congrArg (fun k : Fin ts.length => ts[k.val].name right) same

def unitScore (ts : List UnitTerm) (z : Fin (2*ts.length) → Int) : Int :=
  ((List.finRange ts.length).map fun i => ts[i.val].read (z (port i false)) (z (port i true))).sum

theorem unit_score_coherent (ts : List UnitTerm) (s : Nat → Int) :
    unitScore ts (fun p => s (termLabel ts p)) = (ts.map (fun t => t.read (s (t.name false)) (s (t.name true)))).sum := by
  unfold unitScore
  congr 1
  have rewrite : ((List.finRange ts.length).map fun i =>
      ts[i.val].read (s (termLabel ts (port i false))) (s (termLabel ts (port i true)))) =
      ((List.finRange ts.length).map fun i => ts[i.val].read (s (ts[i.val].name false)) (s (ts[i.val].name true))) := by
    apply List.map_congr_left
    intro i _
    rw [label_at_port,label_at_port]
  rw [rewrite,← List.ofFn_eq_map]
  exact List.ofFn_getElem_eq_map ts (fun t => t.read (s (t.name false)) (s (t.name true)))

theorem unit_terms_energy {m : Model} (positive : ∀ d ∈ m.1, 0 ≤ d.2) (s : Nat → Int) :
    unitScore (unitTerms m) (fun p => s (termLabel (unitTerms m) p)) = energy m s := by
  let value := fun t : UnitTerm => t.read (s (t.name false)) (s (t.name true))
  have units (ds : Charges) (good : ∀ d ∈ ds, 0 ≤ d.2) :
      ((ds.flatMap fun d => List.replicate d.2.natAbs (.square d.1)).map value).sum = (ds.map (unary s)).sum := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      have tail := ih (fun x hx => good x (List.mem_cons_of_mem _ hx))
      have read : value (.square d.1) = (s d.1)^2 := rfl
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_replicate,List.sum_replicate_int,read,tail,Int.natAbs_of_nonneg (good d List.mem_cons_self),unary]
  have products (bs : List Coupling) :
      ((bs.flatMap fun r => List.replicate r.2.natAbs (.product r.1.1 r.1.2 (decide (r.2 < 0)))).map value).sum =
      (bs.map (bond s)).sum := by
    induction bs with
    | nil => rfl
    | cons r bs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
        List.map_replicate,List.sum_replicate_int,ih]
      by_cases neg : r.2 < 0
      · have read : value (.product r.1.1 r.1.2 (decide (r.2<0))) = -(s r.1.1*s r.1.2) := by
          simp [value,UnitTerm.name,UnitTerm.read,neg]
        rw [read,Int.ofNat_natAbs_of_nonpos neg.le]
        unfold bond
        ring
      · have read : value (.product r.1.1 r.1.2 (decide (r.2<0))) = s r.1.1*s r.1.2 := by
          simp [value,UnitTerm.name,UnitTerm.read,neg]
        rw [read,Int.natAbs_of_nonneg (le_of_not_gt neg)]
        unfold bond
        ring
  rw [unit_score_coherent,unitTerms,List.map_append,List.sum_append,energy]
  exact congrArg₂ (· + ·) (units m.1 positive) (products m.2)

private def indicator (a b : Int) : Int := if a = b then 0 else 1

private theorem unit_value_bounds (t : UnitTerm) {a b : Int} (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hb : b = -1 ∨ b = 0 ∨ b = 1) : -1 ≤ t.read a b ∧ t.read a b ≤ 1 := by
  cases t with
  | square v => rcases ha with rfl | rfl | rfl <;> norm_num [UnitTerm.read]
  | product u v neg =>
    cases neg <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num [UnitTerm.read]

private theorem local_repair (t : UnitTerm) {a b x y : Int}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    t.read x y ≤ t.read a b + 2*(indicator a x+indicator b y) := by
  obtain ⟨lo,_⟩ := unit_value_bounds t ha hb
  obtain ⟨_,hi⟩ := unit_value_bounds t hx hy
  by_cases same : a = x
  · subst x
    by_cases other : b = y
    · subst y
      simp [indicator]
    · simp only [indicator,ite_eq_right other]
      omega
  · by_cases other : b = y
    · subst y
      simp only [indicator,ite_eq_right same]
      omega
    · simp only [indicator,ite_eq_right same,ite_eq_right other]
      omega

private theorem port_unique {n : Nat} (side : Bool) : Function.Injective (port (n := n) · side) := by
  intro i j eq
  have same := congrArg Fin.val eq
  cases side <;> simp [port] at same <;> apply Fin.ext <;> omega

private theorem distinct_side {n : Nat} (i j : Fin n) : port i false ≠ port j true := by
  intro eq
  have same := congrArg Fin.val eq
  simp [port] at same
  omega

private theorem count_indicator {α : Type} (xs : List α) (a b : α → Int) :
    (xs.map (fun i => indicator (a i) (b i))).sum = ((xs.filter (fun i => a i != b i)).length : Int) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    by_cases same : a i = b i
    · have bit : (a i != b i) = false := by simp [same]
      simp only [List.map_cons,List.sum_cons,indicator,ite_eq_left same,zero_add,List.filter_cons,bit,
        Bool.false_eq_true,ite_false]
      exact ih
    · have bit : (a i != b i) = true := bne_iff_ne.mpr same
      simp only [List.map_cons,List.sum_cons,indicator,ite_eq_right same,List.filter_cons,bit,ite_true,
        List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (congrArg (1 + ·) ih).trans (Int.add_comm ..)

private theorem port_indicator_bound (ts : List UnitTerm) (s t : Nat → Int) :
    ((List.finRange ts.length).map fun i => indicator (s (terminal (port i false))) (t (termLabel ts (port i false)))+
      indicator (s (terminal (port i true))) (t (termLabel ts (port i true)))).sum ≤
      (changes (termLabel ts) s t : Int) := by
  let mismatched (side : Bool) := (List.finRange ts.length).filter fun i =>
    s (terminal (port i side)) != t (termLabel ts (port i side))
  let selected := (mismatched false).map (port · false) ++ (mismatched true).map (port · true)
  have no (side : Bool) : ((mismatched side).map (port · side)).Nodup :=
    ((List.nodup_finRange ts.length).filter _).map (port_unique side)
  have nodup : selected.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨no false,no true,?_⟩
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact distinct_side i j
  have contained : selected ⊆ changed (termLabel ts) s t := by
    intro p hp
    rcases List.mem_append.mp hp with left | right
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp left
      exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hi).2⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp right
      exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hi).2⟩
  have bound := nodup.length_le_of_subset contained
  simp only [selected,List.length_append,List.length_map] at bound
  rw [List.sum_map_add,count_indicator,count_indicator]
  change ((mismatched false).length : Int)+(mismatched true).length ≤ (changes (termLabel ts) s t : Int)
  exact_mod_cast bound

theorem unit_repair_bound (ts : List UnitTerm) {s : Nat → Int} (valid : Ternary s) :
    unitScore ts (fun p => rounded (termLabel ts) s (termLabel ts p)) ≤
      unitScore ts (fun p => s (terminal p)) + 2*penalty (termLabel ts) s := by
  let t := rounded (termLabel ts) s
  let left := fun p : Fin (2*ts.length) => s (terminal p)
  let right := fun p : Fin (2*ts.length) => t (termLabel ts p)
  let defects := fun i : Fin ts.length => indicator (left (port i false)) (right (port i false))+
    indicator (left (port i true)) (right (port i true))
  have ht := rounded_ternary (label := termLabel ts) valid
  have bounded := port_indicator_bound ts s t
  have penaltyCost := repair_bound (termLabel ts) s
  have row (i : Fin ts.length) : ts[i.val].read (right (port i false)) (right (port i true)) ≤
      ts[i.val].read (left (port i false)) (left (port i true))+2*defects i :=
    local_repair ts[i.val] (valid _) (valid _) (ht _) (ht _)
  have total : unitScore ts right ≤ unitScore ts left+2*((List.finRange ts.length).map defects).sum := by
    unfold unitScore
    rw [← List.sum_map_mul_left,← List.sum_map_add]
    exact List.sum_le_sum (fun i _ => row i)
  change unitScore ts right ≤ unitScore ts left + 2*penalty (termLabel ts) s
  change ((List.finRange ts.length).map defects).sum ≤ (changes (termLabel ts) s t : Int) at bounded
  change (changes (termLabel ts) s t : Int) ≤ penalty (termLabel ts) s at penaltyCost
  omega

#print axioms label_at_port
#print axioms unit_terms_energy
#print axioms unit_repair_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
