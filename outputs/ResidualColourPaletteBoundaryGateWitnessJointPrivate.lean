import ResidualColourPaletteBoundaryGateWitnessPrivateBlockersNative

/-! Two proposed private demands forbid their unselected literals in the
retained cover. A residual formula enforces exactly the choices left after
imposing both private demands and the three fixed pins. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open WitnessSeparator (joinAnswers join_true join_false)

set_option maxRecDepth 6500
set_option maxHeartbeats 2100000

abbrev Problem := CNF Nat × CNF Nat × Pivot
abbrev Frame := CNF Nat × Zone

def units (p : Pivot) : CNF Nat := [[p.1],[p.2.1],[p.2.2]]

def frame (q : Problem) : Frame :=
  (q.1 ++ units q.2.2,build q.1,q.2)

def unhit (p : Pivot) (r : Clause Nat) : Bool := !r.contains p.2.1 && !r.contains p.2.2

def residual (q : Zone × RowPair) : CNF Nat :=
  (q.1.2.1.filter (unhit q.1.2.2)).map fun r => r.filter (permitted q)

def compiled (q : Frame × RowPair) : CNF Nat :=
  q.1.1 ++ residual (q.1.2,q.2)

def leftChoices (q : Problem) : CNF Nat :=
  q.2.1.filter fun r => privateCandidate r q.2.2.2.1 q.2.2.2.2

def rightChoices (q : Problem) : CNF Nat :=
  q.2.1.filter fun r => privateCandidate r q.2.2.2.2 q.2.2.2.1

def pairs (q : Problem) : List RowPair :=
  let right := rightChoices q
  (leftChoices q).flatMap fun l => right.map fun r => (l,r)

def Fixed (q : Problem) (p : RowPair) : Prop :=
  ∃ ps, covers (q.2.1,ps) = true ∧ BinaryClauseMinimum.Model q.1 (q.2.2.1::ps) ∧
    PrivateFor ps q.2.2.2.1 p.1 ∧ PrivateFor ps q.2.2.2.2 p.2

def ExistsJoint (q : Problem) : Prop :=
  q.2.2.2.1 ≠ q.2.2.2.2 ∧
    ∃ l ∈ q.2.1,∃ r ∈ q.2.1,Fixed q (l,r)

def checkPair (q : Frame × RowPair) : Option Bool :=
  Exchange.binaryAnswer (q.1.1,residual (q.1.2,q.2))

def answer (q : Problem) : Option Bool :=
  if q.2.2.2.1 == q.2.2.2.2 then some false else
    let saved := frame q
    joinAnswers ((pairs q).map fun r => checkPair (saved,r))

theorem units_exact (p : Pivot) (a : Nat → Bool) :
    (units p).eval a = true ↔ a p.1.1 = p.1.2 ∧ a p.2.1.1 = p.2.1.2 ∧ a p.2.2.1 = p.2.2.2 := by
  simp [units,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem unhit_exact {p : Pivot} {r : Clause Nat} :
    unhit p r = true ↔ p.2.1 ∉ r ∧ p.2.2 ∉ r := by simp [unhit]

theorem residual_rows {q : Zone × RowPair} {r : Clause Nat} :
    r ∈ residual q ↔ ∃ old ∈ q.1.2.1,unhit q.1.2.2 old = true ∧ r = old.filter (permitted q) := by
  simp only [residual,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨old,⟨hr,off⟩,eq⟩
    exact ⟨old,hr,off,eq.symm⟩
  · rintro ⟨old,hr,off,rfl⟩
    exact ⟨old,⟨hr,off⟩,rfl⟩

theorem width_residual {q : Zone × RowPair} {k : Nat}
    (bounded : ∀ r ∈ q.1.2.1,r.length ≤ k) : ∀ r ∈ residual q,r.length ≤ k := by
  intro r hr
  obtain ⟨old,used,_,rfl⟩ := residual_rows.mp hr
  exact (List.length_filter_le ..).trans (bounded _ used)

theorem pairs_exact {q : Problem} {p : RowPair} :
    p ∈ pairs q ↔ p.1 ∈ q.2.1 ∧ p.2 ∈ q.2.1 ∧
      privateCandidate p.1 q.2.2.2.1 q.2.2.2.2 = true ∧
      privateCandidate p.2 q.2.2.2.2 q.2.2.2.1 = true := by
  simp only [pairs,leftChoices,rightChoices,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨l,⟨hl,one⟩,r,⟨hr,two⟩,rfl⟩
    exact ⟨hl,hr,one,two⟩
  · rintro ⟨hl,hr,one,two⟩
    exact ⟨p.1,⟨hl,one⟩,p.2,⟨hr,two⟩,rfl⟩

theorem pairs_count (q : Problem) : (pairs q).length ≤ q.2.1.length * q.2.1.length := by
  have left : (leftChoices q).length ≤ q.2.1.length := List.length_filter_le ..
  have right : (rightChoices q).length ≤ q.2.1.length := List.length_filter_le ..
  have total : (pairs q).length = (leftChoices q).length * (rightChoices q).length := by
    simp [pairs,List.length_flatMap,List.map_const',List.sum_replicate]
  rw [total]
  exact Nat.mul_le_mul left right

private theorem model_pair {b : CNF Nat} (thin : Binary b) (a : Nat → Bool) (base : b.eval a = true)
    {u v : Lit} (hu : a u.1 = u.2) (hv : a v.1 = v.2) :
    conflict (build b,u,v) = false := by
  apply (pair_compatible thin u v).mpr
  refine ⟨a,base,fun t ht => ?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl
  · exact hu
  · exact hv

theorem compiled_exact {b rs : CNF Nat} (thin : Binary b) {x u v : Lit} {l r : Clause Nat}
    (hl : l ∈ rs) (hr : r ∈ rs) (left : privateCandidate l u v = true)
    (right : privateCandidate r v u = true) :
    (compiled (frame (b,rs,x,u,v),(l,r))).Satisfiable ↔ Fixed (b,rs,x,u,v) (l,r) := by
  let q : Zone × RowPair := ((build b,rs,x,u,v),(l,r))
  obtain ⟨uL,noVL⟩ := privateCandidate_exact.mp left
  obtain ⟨vR,noUR⟩ := privateCandidate_exact.mp right
  constructor
  · rintro ⟨a,good⟩
    change ((b ++ units (x,u,v)) ++ residual q).eval a = true at good
    obtain ⟨⟨base,pinned⟩,tail⟩ :
        (b.eval a = true ∧ (units (x,u,v)).eval a = true) ∧ (residual q).eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using good
    obtain ⟨onX,onU,onV⟩ := (units_exact _ _).mp pinned
    let extras := (residual q).flatten.filter fun t => a t.1 == t.2
    let ps := u::v::extras
    have allowedExtra {t : Lit} (ht : t ∈ extras) : permitted q t = true := by
      obtain ⟨row,hr,here⟩ := List.mem_flatten.mp (List.mem_filter.mp ht).1
      obtain ⟨old,_,_,rfl⟩ := residual_rows.mp hr
      exact (List.mem_filter.mp here).2
    refine ⟨ps,covers_exact.mpr ?_,⟨a,base,?_⟩,⟨uL,?_⟩,⟨vR,?_⟩⟩
    · intro row rowIn
      by_cases hu : u ∈ row
      · exact ⟨u,hu,List.mem_cons_self⟩
      by_cases hv : v ∈ row
      · exact ⟨v,hv,List.mem_cons_of_mem _ List.mem_cons_self⟩
      have existsRow : row.filter (permitted q) ∈ residual q :=
        residual_rows.mpr ⟨row,rowIn,unhit_exact.mpr ⟨hu,hv⟩,rfl⟩
      obtain ⟨t,there,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp tail _ existsRow)
      have added : t ∈ extras :=
        List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨_,existsRow,there⟩,beq_iff_eq.mpr value⟩
      exact ⟨t,(List.mem_filter.mp there).1,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ added)⟩
    · intro t ht
      change t ∈ x::u::v::extras at ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | rfl | rfl | extra
      · exact onX
      · exact onU
      · exact onV
      · exact beq_iff_eq.mp (List.mem_filter.mp extra).2
    · intro t here picked
      rcases List.mem_cons.mp picked with eq | more
      · exact eq
      · rcases List.mem_cons.mp more with rfl | extra
        · exact (noVL here).elim
        · exact ((permitted_exact.mp (allowedExtra extra)).1 here).elim
    · intro t here picked
      rcases List.mem_cons.mp picked with rfl | more
      · exact (noUR here).elim
      · rcases List.mem_cons.mp more with eq | extra
        · exact eq
        · exact ((permitted_exact.mp (allowedExtra extra)).2.1 here).elim
  · rintro ⟨ps,cover,⟨a,base,selected⟩,onlyU,onlyV⟩
    obtain ⟨t,atL,keepL⟩ := covers_exact.mp cover l hl
    obtain ⟨w,atR,keepR⟩ := covers_exact.mp cover r hr
    have pinU : u ∈ ps := by
      have eq : t = u := onlyU.2 _ atL keepL
      exact eq ▸ keepL
    have pinV : v ∈ ps := by
      have eq : w = v := onlyV.2 _ atR keepR
      exact eq ▸ keepR
    have xu := selected _ List.mem_cons_self
    have yu := selected _ (List.mem_cons_of_mem _ pinU)
    have zv := selected _ (List.mem_cons_of_mem _ pinV)
    have tail : (residual q).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro row hr
      obtain ⟨old,had,miss,rfl⟩ := residual_rows.mp hr
      obtain ⟨p,inOld,chosen⟩ := covers_exact.mp cover old had
      obtain ⟨noU,noV⟩ := unhit_exact.mp miss
      have notL : p ∉ l := fun h => noU ((onlyU.2 _ h chosen) ▸ inOld)
      have notR : p ∉ r := fun h => noV ((onlyV.2 _ h chosen) ▸ inOld)
      have yes := selected _ (List.mem_cons_of_mem _ chosen)
      have allowed : permitted q p = true :=
        permitted_exact.mpr ⟨notL,notR,model_pair thin a base xu yes,model_pair thin a base yu yes,
          model_pair thin a base zv yes⟩
      exact (Clause.eval_eq_true_iff ..).mpr ⟨p,List.mem_filter.mpr ⟨inOld,allowed⟩,yes⟩
    have pins : (units (x,u,v)).eval a = true := (units_exact _ _).mpr ⟨xu,yu,zv⟩
    exact ⟨a,by simp [compiled,frame,CNF.eval_append,base,pins,show
      (residual ((build b,rs,x,u,v),(l,r))).eval a = true from tail]⟩

theorem joint_iff_pairs {q : Problem} :
    ExistsJoint q ↔ ∃ p ∈ pairs q,Fixed q p := by
  rcases q with ⟨b,rs,x,u,v⟩
  constructor
  · rintro ⟨apart,l,hl,r,hr,ps,cover,live,pl,pr⟩
    obtain ⟨s,atL,hL⟩ := covers_exact.mp cover l hl
    obtain ⟨t,atR,hR⟩ := covers_exact.mp cover r hr
    have pinU : u ∈ ps := by
      have eq : s = u := pl.2 _ atL hL
      exact eq ▸ hL
    have pinV : v ∈ ps := by
      have eq : t = v := pr.2 _ atR hR
      exact eq ▸ hR
    have left := privateCandidate_exact.mpr ⟨pl.1,fun h => apart (pl.2 _ h pinV).symm⟩
    have right := privateCandidate_exact.mpr ⟨pr.1,fun h => apart (pr.2 _ h pinU)⟩
    exact ⟨(l,r),pairs_exact.mpr ⟨hl,hr,left,right⟩,ps,cover,live,pl,pr⟩
  · rintro ⟨⟨l,r⟩,chosen,fixed⟩
    obtain ⟨hl,hr,left,_⟩ := pairs_exact.mp chosen
    have apart : u ≠ v := fun eq => (privateCandidate_exact.mp left).2 (eq ▸ (privateCandidate_exact.mp left).1)
    exact ⟨apart,l,hl,r,hr,fixed⟩

theorem checkPair_exact {q : Problem} (thin : Binary q.1) {p : RowPair} (used : p ∈ pairs q)
    {value : Bool} (found : checkPair (frame q,p) = some value) : value = true ↔ Fixed q p := by
  rcases q with ⟨b,rs,x,u,v⟩
  rcases p with ⟨l,r⟩
  have shortened : Binary (b ++ units (x,u,v)) := by
    intro row hr
    rcases List.mem_append.mp hr with base | pins
    · exact thin _ base
    · simp only [units,List.mem_cons,List.mem_nil_iff,or_false] at pins
      rcases pins with rfl | rfl | rfl <;> exact Nat.le_succ 1
  obtain ⟨hl,hr,left,right⟩ := pairs_exact.mp used
  exact (Exchange.binaryAnswer_exact shortened found).trans (compiled_exact thin hl hr left right)

theorem checkPair_available (q : Problem) (p : RowPair)
    (short : Closure.Short (residual ((frame q).2,p))) : (checkPair (frame q,p)).isSome = true :=
  (Dominance.binaryAnswer_available _ _).mpr short

theorem answer_exact {q : Problem} (thin : Binary q.1) {value : Bool}
    (found : answer q = some value) : value = true ↔ ExistsJoint q := by
  unfold answer at found
  split at found
  · rename_i same
    have eq := beq_iff_eq.mp same
    obtain rfl : false = value := Option.some.inj found
    exact iff_of_false (by decide) (fun h => h.1 eq)
  · cases value with
    | false =>
      refine iff_of_false (by decide) (fun h => ?_)
      obtain ⟨p,used,fixed⟩ := joint_iff_pairs.mp h
      have hit := join_false found _ (List.mem_map_of_mem used)
      exact Bool.false_ne_true ((checkPair_exact thin used hit).mpr fixed)
    | true =>
      obtain ⟨p,used,hit⟩ := List.mem_map.mp (join_true found)
      exact ⟨fun _ => joint_iff_pairs.mpr ⟨p,used,(checkPair_exact thin used hit).mp rfl⟩,fun _ => rfl⟩

theorem answer_available (q : Problem)
    (short : ∀ p ∈ pairs q, Closure.Short (residual ((frame q).2,p))) :
    (answer q).isSome = true := by
  unfold answer
  split
  · rfl
  · let seen := (pairs q).map fun p => checkPair (frame q,p)
    have all (x : Option Bool) (here : x ∈ seen) : ∃ b,x = some b := by
      obtain ⟨p,used,rfl⟩ := List.mem_map.mp here
      exact Option.isSome_iff_exists.mp (checkPair_available q p (short p used))
    change (joinAnswers seen).isSome = true
    unfold joinAnswers
    split
    · rfl
    · rename_i noTrue
      have allFalse : seen.all (· == some false) = true := by
        apply List.all_eq_true.mpr
        intro x hx
        obtain ⟨b,rfl⟩ := all x hx
        cases b with
        | false => rfl
        | true => exact (noTrue (List.contains_iff_mem.mpr hx)).elim
      simp [allFalse]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint
