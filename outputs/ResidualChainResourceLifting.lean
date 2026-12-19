import ResidualChainResourceMatchingNative

/-! Restore carriers from reachability after the selected tickets disable transitions. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting

open Cslib.Logic.PL

set_option maxHeartbeats 570000

def coversClause (r : Clause Nat) : Bool :=
  (((readUnit true r).isSome || (readUnit false r).isSome) || (readEdge r).isSome) || negativePair r

def functional (edges : List Edge) : Bool :=
  edges.all fun e => edges.all fun d => e.1 != d.1 || e == d

def carriers (f : CNF Nat) : List Nat :=
  let ns := network f
  roots f ++ (ns.2 ++ (ns.1.map Prod.fst ++ ns.1.map (fun e => e.2.2)))

def tickets (f : CNF Nat) : List Nat :=
  (network f).1.map (fun e => e.2.1) ++ (collisionTable f).flatten.map Prod.fst

def separated (f : CNF Nat) : Bool :=
  let names := tickets f
  (carriers f).all fun v => !names.contains v

def checked (f : CNF Nat) : Bool := (f.all coversClause && functional (network f).1) && separated f

theorem functional_exact (edges : List Edge) :
    functional edges = true ↔ ∀ e ∈ edges,∀ d ∈ edges,e.1 = d.1 → e = d := by
  simp only [functional,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro ok e he d hd eq
    exact (ok e he d hd).resolve_left (fun no => no eq)
  · intro ok e he d hd
    by_cases eq : e.1 = d.1
    · exact .inr (ok e he d hd eq)
    · exact .inl eq

private theorem next_of_functional {ns : Network} (one : functional ns.1 = true) {e : Edge}
    (he : e ∈ ns.1) : next ns e.1 = some e := by
  unfold next
  cases h : ns.1.find? (fun d => d.1 == e.1) with
  | none => exact ((List.find?_eq_none.mp h) e he (beq_self_eq_true _)).elim
  | some d =>
    have key : (d.1 == e.1) = true := List.find?_some (p := fun d : Edge => d.1 == e.1) h
    have eD := (functional_exact _).mp one d (List.mem_of_find?_eq_some h) e he (beq_iff_eq.mp key)
    exact congrArg some eD

private def hop (ns : Network) (v : Nat) : Nat := (walkStep ns (v,[])).1

private theorem hop_step (ns : Network) (s : Walk) : (walkStep ns s).1 = hop ns s.1 := by
  unfold hop walkStep
  split
  · rfl
  cases next ns s.1 <;> rfl

private theorem hop_walk (ns : Network) (k v : Nat) :
    ((walkStep ns)^[k] (v,[])).1 = (hop ns)^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hop_step,ih]

private theorem stop_fixed {ns : Network} {s : Walk} (atStop : s.1 ∈ ns.2) : walkStep ns s = s := by
  have there := List.contains_iff_mem.mpr atStop
  unfold walkStep
  rw [ite_eq_left there]

private theorem repeat_fixed {A : Type} {f : A → A} {s : A} (fixed : f s = s) (k : Nat) :
    f^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,fixed]

private theorem stop_agree_le {ns : Network} {r i j : Nat} (le : i ≤ j)
    (stop : ((walkStep ns)^[i] (r,[])).1 ∈ ns.2) :
    (walkStep ns)^[j] (r,[]) = (walkStep ns)^[i] (r,[]) := by
  have fixed := stop_fixed stop
  have after := repeat_fixed fixed (j-i)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel le] at after
  exact after

private theorem stop_agree {ns : Network} {r i j : Nat}
    (left : ((walkStep ns)^[i] (r,[])).1 ∈ ns.2) (right : ((walkStep ns)^[j] (r,[])).1 ∈ ns.2) :
    (walkStep ns)^[i] (r,[]) = (walkStep ns)^[j] (r,[]) :=
  (Nat.le_total i j).elim (fun order => (stop_agree_le order left).symm) (fun order => stop_agree_le order right)

private theorem hop_stuck {ns : Network} {v : Nat} (h : next ns v = none) : hop ns v = v := by
  unfold hop walkStep
  split
  · rfl
  · simp only [h,Option.map_none,Option.getD_none]

private theorem first_stop_bound {ns : Network} {r : Nat}
    (hit : ∃ k, (hop ns)^[k] r ∈ ns.2) : Nat.find hit ≤ ns.1.length := by
  classical
  let k := Nat.find hit
  have endReached : (hop ns)^[k] r ∈ ns.2 := Nat.find_spec hit
  have noEarlier {i : Nat} (hi : i < k) : (hop ns)^[i] r ∉ ns.2 := fun h =>
    (Nat.not_le_of_lt hi) (Nat.find_min' hit h)
  let point (i : Fin k) : Nat := (hop ns)^[i.val] r
  have noRepeat (i j : Fin k) (order : i.val < j.val) (eq : point i = point j) : False := by
    have same := congrArg ((hop ns)^[k-j.val]) eq
    change (hop ns)^[k-j.val] ((hop ns)^[i.val] r) = (hop ns)^[k-j.val] ((hop ns)^[j.val] r) at same
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel j.isLt.le] at same
    exact noEarlier (show k-j.val+i.val < k by omega) (same.symm ▸ endReached)
  have inj : Function.Injective point := by
    intro i j eq
    by_contra ne
    exact (Nat.lt_or_gt_of_ne (fun same => ne (Fin.ext same))).elim
      (fun lt => noRepeat i j lt eq) (fun lt => noRepeat j i lt eq.symm)
  have source (i : Fin k) : point i ∈ ns.1.map Prod.fst := by
    cases found : next ns (point i) with
    | none =>
      have fixed := repeat_fixed (hop_stuck found) (k-i.val)
      change (hop ns)^[k-i.val] ((hop ns)^[i.val] r) = point i at fixed
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel i.isLt.le] at fixed
      have reached : point i ∈ ns.2 := fixed ▸ endReached
      exact (noEarlier i.isLt reached).elim
    | some e =>
      unfold next at found
      have key : (e.1 == point i) = true :=
        List.find?_some (p := fun d : Edge => d.1 == point i) found
      exact (beq_iff_eq.mp key) ▸ List.mem_map_of_mem (f := Prod.fst) (List.mem_of_find?_eq_some found)
  have sub : (Finset.univ.image point) ⊆ (ns.1.map Prod.fst).toFinset := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact List.mem_toFinset.mpr (source i)
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at count
  exact count.trans (by simpa only [List.length_map] using List.toFinset_card_le (ns.1.map Prod.fst))

theorem sink_within_fuel {ns : Network} {r k : Nat} (hit : ((walkStep ns)^[k] (r,[])).1 ∈ ns.2) :
    (walk ns r).1 ∈ ns.2 := by
  have existsHop : ∃ t, (hop ns)^[t] r ∈ ns.2 := ⟨k,hop_walk ns k r ▸ hit⟩
  have short := first_stop_bound existsHop
  have found : ((walkStep ns)^[Nat.find existsHop] (r,[])).1 ∈ ns.2 := by
    rw [hop_walk]
    exact Nat.find_spec existsHop
  have later := stop_agree_le short found
  change ((walkStep ns)^[ns.1.length] (r,[])).1 ∈ ns.2
  rw [later]
  exact found

/-- Reachability after satisfied tickets remove their edges. Outgoing links of sinks are irrelevant
    once no sink can be reached. -/
inductive Live (ns : Network) (starts : List Nat) (a : Nat → Bool) : Nat → Prop
  | root {r} : r ∈ starts → Live ns starts a r
  | link {e : Edge} : e ∈ ns.1 → e.1 ∉ ns.2 → a e.2.1 = false →
      Live ns starts a e.1 → Live ns starts a e.2.2

private theorem live_walk {ns : Network} {starts : List Nat} {a : Nat → Bool} (one : functional ns.1 = true)
    {v : Nat} (live : Live ns starts a v) :
    ∃ r ∈ starts,∃ k, ((walkStep ns)^[k] (r,[])).1 = v ∧
      ∀ x ∈ ((walkStep ns)^[k] (r,[])).2,a x = false := by
  induction live with
  | root used => exact ⟨_,used,0,rfl,fun _ hl => (List.not_mem_nil hl).elim⟩
  | @link e used continues off _ ih =>
    obtain ⟨r,hr,k,here,allFalse⟩ := ih
    let state := (walkStep ns)^[k] (r,[])
    have noStop : ¬ ns.2.contains state.1 = true := fun yes =>
      continues (here ▸ List.contains_iff_mem.mp yes)
    have progress : walkStep ns state = (e.2.2,e.2.1 :: state.2) := by
      have next' : next ns state.1 = some e := by rw [here]; exact next_of_functional one used
      rw [walkStep,ite_eq_right noStop,next']
      rfl
    refine ⟨r,hr,k+1,?_,?_⟩
    · rw [Function.iterate_succ_apply',progress]
    · rw [Function.iterate_succ_apply',progress]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | earlier
      · exact off
      · exact allFalse x earlier

theorem no_live_sink {f : CNF Nat} {a : Nat → Bool}
    (one : functional (network f).1 = true)
    (supply : ∀ xs ∈ demands f,∃ x ∈ xs,a x = true) {v : Nat}
    (live : Live (network f) (roots f) a v) : v ∉ (network f).2 := by
  intro sink
  obtain ⟨r,hr,k,location,off⟩ := live_walk one live
  let ns := network f
  have here : ((walkStep ns)^[k] (r,[])).1 ∈ ns.2 := location.symm ▸ sink
  have final := sink_within_fuel here
  have equal : (walkStep ns)^[k] (r,[]) = walk ns r := stop_agree here final
  have found : demandOf ns r = some (walk ns r).2 := by
    unfold demandOf
    simp only [List.contains_iff_mem,final,ite_true]
  have offered : (walk ns r).2 ∈ demands f := List.mem_filterMap.mpr ⟨r,hr,found⟩
  obtain ⟨x,hx,on⟩ := supply _ offered
  exact Bool.false_ne_true ((off x (equal.symm ▸ hx)).symm.trans on)

noncomputable def restore (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool := by
  classical
  exact if (carriers f).contains v then decide (Live (network f) (roots f) a v) else a v

private theorem restore_carrier {f : CNF Nat} {a : Nat → Bool} {v : Nat} (flag : v ∈ carriers f) :
    restore f a v = true ↔ Live (network f) (roots f) a v := by
  classical
  have found := List.contains_iff_mem.mpr flag
  simp only [restore,found,ite_true,decide_eq_true_eq]

private theorem restore_ticket {f : CNF Nat} (apart : separated f = true)
    (a : Nat → Bool) {v : Nat} (seat : v ∈ tickets f) : restore f a v = a v := by
  have notCarrier : v ∉ carriers f := by
    intro h
    have off : !(tickets f).contains v = true := List.all_eq_true.mp apart v h
    rw [List.contains_iff_mem.mpr seat] at off
    exact Bool.false_ne_true off
  classical
  simp only [restore,List.contains_iff_mem,notCarrier,ite_false]

theorem restore_exact {f : CNF Nat} (cert : checked f = true) {a : Nat → Bool}
    (model : (project f (demands f)).eval a = true) : f.eval (restore f a) = true := by
  obtain ⟨⟨cover,one⟩,apart⟩ := (Bool.and_eq_true_iff.mp cert).imp_left Bool.and_eq_true_iff.mp
  rw [project,CNF.eval_append,Bool.and_eq_true] at model
  have supply := (positiveRows_eval a).mp model.2
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have status := List.all_eq_true.mp cover r used
  rcases Bool.or_eq_true_iff.mp status with decoded | collision
  · rcases Bool.or_eq_true_iff.mp decoded with units | step
    · rcases Bool.or_eq_true_iff.mp units with root | sink
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp root
        have atRoot : v ∈ roots f := List.mem_filterMap.mpr ⟨r,used,hv⟩
        have flag : v ∈ carriers f := List.mem_append_left _ atRoot
        have on : restore f a v = true := (restore_carrier flag).mpr (Live.root atRoot)
        rw [(readUnit_exact ..).mp hv]
        simp [Clause.eval_cons,Literal.eval,on]
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp sink
        have atSink : v ∈ (network f).2 := List.mem_filterMap.mpr ⟨r,used,hv⟩
        have flag : v ∈ carriers f := List.mem_append_right _ (List.mem_append_left _ atSink)
        have off : restore f a v = false := Bool.eq_false_of_not_eq_true fun on =>
          no_live_sink one supply ((restore_carrier flag).mp on) atSink
        rw [(readUnit_exact ..).mp hv]
        simp [Clause.eval_cons,Literal.eval,off]
    · obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp step
      have seen : e ∈ (network f).1 := List.mem_filterMap.mpr ⟨r,used,he⟩
      have here : e.1 ∈ carriers f :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem seen)))
      have there : e.2.2 ∈ carriers f :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem seen)))
      have seat : e.2.1 ∈ tickets f := List.mem_append_left _ (List.mem_map_of_mem seen)
      rw [(readEdge_exact ..).mp he]
      by_cases source : restore f a e.1 = true
      · by_cases available : a e.2.1 = true
        · simp [sourceClause,Clause.eval_cons,Literal.eval,source,restore_ticket apart a seat,available]
        · have live := (restore_carrier here).mp source
          have nextLive := Live.link seen (no_live_sink one supply live) (Bool.eq_false_of_not_eq_true available) live
          have destination := (restore_carrier there).mpr nextLive
          simp [sourceClause,Clause.eval_cons,Literal.eval,source,destination]
      · simp [sourceClause,Clause.eval_cons,Literal.eval,Bool.eq_false_of_not_eq_true source]
  · have inTable : r ∈ collisionTable f := List.mem_filter.mpr ⟨used,collision⟩
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model.1 r inTable)
    have slot : l.1 ∈ tickets f := List.mem_append_right _
      (List.mem_map_of_mem (List.mem_flatten.mpr ⟨r,inTable,hl⟩))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(restore_ticket apart a slot).trans on⟩

theorem checked_sat {f : CNF Nat} (ok : checked f = true) :
    (project f (demands f)).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,yes⟩ => ⟨restore f a,restore_exact ok yes⟩,fun ⟨a,yes⟩ => ⟨a,project_model yes⟩⟩

end CanonicalResidual.ChainMatching.Resources.Lifting
