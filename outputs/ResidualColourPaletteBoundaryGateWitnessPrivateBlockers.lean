import ResidualColourPaletteBoundaryGateWitnessTwoWayReplacementNative

/-! A pair of blockers matters only if both can occur in an irredundant
cover of the demands untouched by deleting the intended pivot. Search for
their private rows before considering further assignments. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2200000

abbrev Pivot := Lit × Lit × Lit
abbrev Zone := Oracle × CNF Nat × Pivot
abbrev RowPair := Clause Nat × Clause Nat
abbrev Search := Oracle × CNF Nat × Book
abbrev Separation := (Oracle × CNF Nat) × (Lit × Clause Nat × Clause Nat)

def outside (rs : CNF Nat) (x : Lit) : CNF Nat := rs.filter fun r => !r.contains x

def privateCandidate (r : Clause Nat) (u v : Lit) : Bool := r.contains u && !r.contains v

def fitsThree (o : Oracle) (p : Pivot) (t : Lit) : Bool :=
  !conflict (o,p.1,t) && !conflict (o,p.2.1,t) && !conflict (o,p.2.2,t)

def permitted (q : Zone × RowPair) (t : Lit) : Bool :=
  !q.2.1.contains t && !q.2.2.contains t && fitsThree q.1.1 q.1.2.2 t

def service (q : Zone × RowPair) (r : Clause Nat) : Bool :=
  (r.contains q.1.2.2.2.1 || r.contains q.1.2.2.2.2) || r.any (permitted q)

def rightRow (q : Zone × Clause Nat) (r : Clause Nat) : Bool :=
  privateCandidate r q.1.2.2.2.2 q.1.2.2.2.1 &&
    q.1.2.1.all (service (q.1,(q.2,r)))

def leftRow (q : Zone) (r : Clause Nat) : Bool :=
  privateCandidate r q.2.2.2.1 q.2.2.2.2 &&
    q.2.1.any (rightRow (q,r))

def hasPrivatePair (q : Zone) : Bool := q.2.1.any (leftRow q)

def mayNeedBoth (q : Zone) : Bool :=
  !conflict (q.1,q.2.2.2.1,q.2.2.2.2) &&
  ((q.2.2.2.1 == q.2.2.2.2) || hasPrivatePair q)

def clearAcross (q : Separation) : Bool :=
  q.2.2.1.all fun u => q.2.2.2.all fun v => !mayNeedBoth (q.1.1,q.1.2,q.2.1,u,v)

def gate (q : Oracle × CNF Nat) (p : TwoWay.Pair) : Bool :=
  (p.1.1.2 == p.2.1.2) && (p.1.1.1 != p.2.1.1) &&
  (!conflict (q.1,p.1.1.1,p.1.1.1) && !conflict (q.1,p.2.1.1,p.2.1.1)) &&
  clearAcross ((q.1,outside q.2 p.1.1.2),
    (p.1.1.2,removeLiteral (p.1.2,p.1.1.2),removeLiteral (p.2.2,p.1.1.2)))

def forLeft (q : Search × Record) : Option TwoWay.Pair :=
  q.1.2.2.findSome? fun r =>
    if gate (q.1.1,q.1.2.1) (q.2,r) then some (q.2,r) else none

def choose (q : Search) : Option TwoWay.Pair := q.2.2.findSome? fun r => forLeft (q,r)

theorem outside_exact {rs : CNF Nat} {x : Lit} {r : Clause Nat} :
    r ∈ outside rs x ↔ r ∈ rs ∧ x ∉ r := by simp [outside]

theorem privateCandidate_exact {r : Clause Nat} {u v : Lit} :
    privateCandidate r u v = true ↔ u ∈ r ∧ v ∉ r := by simp [privateCandidate]

theorem permitted_exact {o : Oracle} {rs : CNF Nat} {x u v t : Lit} {l r : Clause Nat} :
    permitted ((o,rs,x,u,v),(l,r)) t = true ↔
      t ∉ l ∧ t ∉ r ∧ conflict (o,x,t) = false ∧ conflict (o,u,t) = false ∧ conflict (o,v,t) = false := by
  simp only [permitted,fitsThree,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,← List.contains_iff_mem]
  tauto

theorem hasPrivatePair_exact {o : Oracle} {rs : CNF Nat} {x u v : Lit} :
    hasPrivatePair (o,rs,x,u,v) = true ↔
      ∃ l ∈ rs,∃ r ∈ rs,privateCandidate l u v = true ∧ privateCandidate r v u = true ∧
        ∀ row ∈ rs, service ((o,rs,x,u,v),(l,r)) row = true := by
  simp only [hasPrivatePair,leftRow,rightRow,List.any_eq_true,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨l,hl,one,r,hr,two,all⟩
    exact ⟨l,hl,r,hr,one,two,all⟩
  · rintro ⟨l,hl,r,hr,one,two,all⟩
    exact ⟨l,hl,one,r,hr,two,all⟩

theorem irredundant_subcover {rs : CNF Nat} {pool : Clause Nat} (covered : covers (rs,pool) = true) :
    ∃ ps ⊆ pool,covers (rs,ps) = true ∧ ∀ t ∈ ps,∃ r ∈ rs,PrivateFor ps t r := by
  let curtailed := rs.map (List.filter pool.contains)
  let ps := pick curtailed
  have picked : ps ⊆ pool := by
    intro t ht
    obtain ⟨r,_,here⟩ := List.mem_flatten.mp (List.mem_dedup.mp ((pick_sublist curtailed).subset ht))
    obtain ⟨prior,_,rfl⟩ := List.mem_map.mp ‹r ∈ curtailed›
    exact List.contains_iff_mem.mp (List.mem_filter.mp here).2
  have curtailed_full : covers (curtailed,pool) = true := by
    apply covers_exact.mpr
    intro r hr
    obtain ⟨prior,old,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,there,on⟩ := covers_exact.mp covered prior old
    exact ⟨t,List.mem_filter.mpr ⟨there,List.contains_iff_mem.mpr on⟩,on⟩
  have nonempty : [] ∉ curtailed := fun h => by
    obtain ⟨t,never,_⟩ := covers_exact.mp curtailed_full [] h
    exact List.not_mem_nil never
  have pared := pick_covers nonempty
  refine ⟨ps,picked,covers_exact.mpr (fun r hr => ?_),fun t seen => ?_⟩
  · obtain ⟨t,found,hit⟩ := covers_exact.mp pared _ (List.mem_map_of_mem hr)
    exact ⟨t,(List.mem_filter.mp found).1,hit⟩
  · obtain ⟨r,here,private_⟩ := pick_private nonempty seen
    obtain ⟨prior,had,rfl⟩ := List.mem_map.mp here
    refine ⟨prior,had,(List.mem_filter.mp private_.1).1,fun l h p => ?_⟩
    exact private_.2 l (List.mem_filter.mpr ⟨h,List.contains_iff_mem.mpr (picked p)⟩) p

private theorem model_pair {b : CNF Nat} (thin : Binary b) {ps : Clause Nat}
    (model : BinaryClauseMinimum.Model b ps) {l r : Lit} (hl : l ∈ ps) (hr : r ∈ ps) :
    conflict (build b,l,r) = false := by
  obtain ⟨a,base,fit⟩ := model
  apply (pair_compatible thin l r).mpr
  refine ⟨a,base,fun t ht => ?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl
  · exact fit _ hl
  · exact fit _ hr

theorem necessary_private_pair {b rs : CNF Nat} (thin : Binary b) {x u v : Lit} {ps : Clause Nat}
    (model : BinaryClauseMinimum.Model b (x::ps)) (cover : covers (rs,ps) = true)
    (ess : ∀ t ∈ ps,∃ r ∈ rs,PrivateFor ps t r) (hu : u ∈ ps) (hv : v ∈ ps) :
    mayNeedBoth (build b,rs,x,u,v) = true := by
  have memU := List.mem_cons_of_mem x hu
  have memV := List.mem_cons_of_mem x hv
  have compatible := model_pair thin model memU memV
  change (!conflict (build b,u,v) && ((u == v) || hasPrivatePair (build b,rs,x,u,v))) = true
  simp only [compatible,Bool.not_false,Bool.true_and,Bool.or_eq_true,beq_iff_eq]
  by_cases same : u = v
  · exact .inl same
  · right
    obtain ⟨l,atL,onlyU⟩ := ess _ hu
    obtain ⟨r,atR,onlyV⟩ := ess _ hv
    refine hasPrivatePair_exact.mpr ⟨l,atL,r,atR,privateCandidate_exact.mpr ⟨onlyU.1,?_⟩,
      privateCandidate_exact.mpr ⟨onlyV.1,?_⟩,?_⟩
    · exact fun found => same (onlyU.2 _ found hv).symm
    · exact fun found => same (onlyV.2 _ found hu)
    · intro row seen
      by_cases uHere : u ∈ row
      · simp [service,uHere]
      by_cases vHere : v ∈ row
      · simp [service,vHere]
      obtain ⟨t,ht,pin⟩ := covers_exact.mp cover _ seen
      apply Bool.or_eq_true_iff.mpr
      right
      refine List.any_eq_true.mpr ⟨t,ht,permitted_exact.mpr ⟨?_,?_,?_,?_,?_⟩⟩
      · intro there
        exact uHere ((onlyU.2 _ there pin) ▸ ht)
      · intro there
        exact vHere ((onlyV.2 _ there pin) ▸ ht)
      · exact model_pair thin model List.mem_cons_self (List.mem_cons_of_mem _ pin)
      · exact model_pair thin model memU (List.mem_cons_of_mem _ pin)
      · exact model_pair thin model memV (List.mem_cons_of_mem _ pin)

theorem clearAcross_exact {o : Oracle} {rs : CNF Nat} {x : Lit} {a b : Clause Nat} :
    clearAcross ((o,rs),(x,a,b)) = true ↔
      ∀ u ∈ a,∀ v ∈ b,mayNeedBoth (o,rs,x,u,v) = false := by
  simp only [clearAcross,List.all_eq_true,Bool.not_eq_true']

def CrossRefuted (b rs : CNF Nat) (x : Lit) (left right : Clause Nat) : Prop :=
  ∀ u ∈ left,∀ v ∈ right,∀ ps,
    BinaryClauseMinimum.Model b (x::ps) → covers (rs,ps) = true →
    (∀ t ∈ ps,∃ r ∈ rs,PrivateFor ps t r) → u ∈ ps → v ∈ ps → False

theorem crossRefuted_of_relaxation {b rs : CNF Nat} (thin : Binary b) {x : Lit}
    {left right : Clause Nat} (clear : clearAcross ((build b,rs),(x,left,right)) = true) :
    CrossRefuted b rs x left right := by
  intro u hu v hv ps model coverage essential inU inV
  have necessary := necessary_private_pair thin model coverage essential inU inV
  exact Bool.false_ne_true ((clearAcross_exact.mp clear u hu v hv).symm.trans necessary)

theorem cover_extension_of {b rs : CNF Nat} (thin : Binary b) {x y z : Lit} {left right alpha ps : Clause Nat}
    (ly : TwoWay.Lists (build b) alpha x y left) (lz : TwoWay.Lists (build b) alpha x z right)
    (vy : conflict (build b,y,y) = false) (vz : conflict (build b,z,z) = false)
    (clear : CrossRefuted b rs x left right)
    (inside : ps ⊆ alpha) (before : BinaryClauseMinimum.Model b (x::ps))
    (covered : covers (rs,ps) = true) :
    ∃ qs ⊆ ps,covers (rs,qs) = true ∧
      (BinaryClauseMinimum.Model b (y::qs) ∨ BinaryClauseMinimum.Model b (z::qs)) := by
  obtain ⟨qs,sub,remain,ess⟩ := irredundant_subcover covered
  have start : BinaryClauseMinimum.Model b (x::qs) := by
    obtain ⟨a,base,pin⟩ := before
    exact ⟨a,base,fun l hl => pin l (List.cons_subset.mpr ⟨List.mem_cons_self,
      fun _ h => List.mem_cons_of_mem _ (sub h)⟩ hl)⟩
  have range : qs ⊆ alpha := fun _ h => inside (sub h)
  refine ⟨qs,sub,remain,?_⟩
  by_cases works : ∀ t ∈ qs,t ∉ left
  · exact .inl ((TwoWay.extend_iff_no_blocker thin ly vy range start).mpr works)
  · push Not at works
    obtain ⟨u,hu,inL⟩ := works
    right
    apply (TwoWay.extend_iff_no_blocker thin lz vz range start).mpr
    intro v hv inR
    exact clear u inL v inR qs start remain ess hu hv

theorem cover_extension {b rs : CNF Nat} (thin : Binary b) {x y z : Lit} {left right alpha ps : Clause Nat}
    (ly : TwoWay.Lists (build b) alpha x y left) (lz : TwoWay.Lists (build b) alpha x z right)
    (vy : conflict (build b,y,y) = false) (vz : conflict (build b,z,z) = false)
    (clear : clearAcross ((build b,rs),(x,left,right)) = true)
    (inside : ps ⊆ alpha) (before : BinaryClauseMinimum.Model b (x::ps))
    (covered : covers (rs,ps) = true) :
    ∃ qs ⊆ ps,covers (rs,qs) = true ∧
      (BinaryClauseMinimum.Model b (y::qs) ∨ BinaryClauseMinimum.Model b (z::qs)) :=
  cover_extension_of thin ly lz vy vz (crossRefuted_of_relaxation thin clear) inside before covered

theorem choose_some {q : Search} {p : TwoWay.Pair} (seen : choose q = some p) :
    p.1 ∈ q.2.2 ∧ p.2 ∈ q.2.2 ∧ gate (q.1,q.2.1) p = true := by
  change q.2.2.findSome? (fun r => forLeft (q,r)) = some p at seen
  obtain ⟨prior,l,post,split,hit,_⟩ := List.findSome?_eq_some_iff.mp seen
  change q.2.2.findSome? (fun r => if gate (q.1,q.2.1) (l,r) then some (l,r) else none) = some p at hit
  obtain ⟨initial,r,rest,parts,works,_⟩ := List.findSome?_eq_some_iff.mp hit
  by_cases good : gate (q.1,q.2.1) (l,r) = true
  · have equal : (l,r) = p := by simpa [good] using works
    subst p
    exact ⟨by rw [split]; exact List.mem_append_right _ List.mem_cons_self,
      by rw [parts]; exact List.mem_append_right _ List.mem_cons_self,good⟩
  · simp [good] at works

theorem cut_exact_of {b rs : CNF Nat} (thin : Binary b) {x y z : Lit} {a c : Clause Nat}
    (yx : y ≠ x) (zx : z ≠ x) (hy : hits rs (y,x) = true) (hz : hits rs (z,x) = true)
    (ly : TwoWay.Lists (build b) (survivors rs x) x y a)
    (lz : TwoWay.Lists (build b) (survivors rs x) x z c)
    (vy : conflict (build b,y,y) = false) (vz : conflict (build b,z,z) = false)
    (clear : CrossRefuted b (outside rs x) x a c) :
    (b ++ TwoWay.cut rs x).Satisfiable ↔ (b ++ rs).Satisfiable := by
  constructor
  · rintro ⟨model,good⟩
    obtain ⟨base,short⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans good)
    have full : rs.eval model = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have row := (CNF.eval_eq_true_iff ..).mp short _ (List.mem_map_of_mem hr)
      obtain ⟨l,there,on⟩ := (Clause.eval_eq_true_iff ..).mp row
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(narrowRow_exact.mp there).1,on⟩
    exact ⟨model,by simp [CNF.eval_append,base,full]⟩
  · rintro ⟨model,good⟩
    obtain ⟨base,full⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans good)
    let pool := (survivors rs x).filter fun t => model t.1 == t.2
    have mark {r : Clause Nat} (hr : r ∈ rs) {l : Lit} (atR : l ∈ r) (other : l ≠ x)
        (on : model l.1 = l.2) : l ∈ pool :=
      List.mem_filter.mpr ⟨survivors_exact.mpr
        ⟨alphabet_exact.mpr (List.mem_flatten.mpr ⟨r,hr,atR⟩),other⟩,beq_iff_eq.mpr on⟩
    have within : pool ⊆ survivors rs x := List.filter_sublist.subset
    have forOutside : covers (outside rs x,pool) = true := by
      apply covers_exact.mpr
      intro r hr
      obtain ⟨had,nox⟩ := outside_exact.mp hr
      obtain ⟨t,atR,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ had)
      exact ⟨t,atR,mark had atR (fun eq => nox (eq ▸ atR)) on⟩
    have discharge {v : Lit} {ps : Clause Nat} (diff : v ≠ x) (all : hits rs (v,x) = true)
        (sub : ps ⊆ pool) (ready : covers (outside rs x,ps) = true)
        (extend : BinaryClauseMinimum.Model b (v::ps)) : (b ++ TwoWay.cut rs x).Satisfiable := by
      obtain ⟨ans,valid,fit⟩ := extend
      have rows : (TwoWay.cut rs x).eval ans = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        obtain ⟨orig,seen,rfl⟩ := List.mem_map.mp hr
        by_cases has : x ∈ orig
        · have here := hits_exact.mp all _ seen has
          have live : v ∈ alphabet rs := alphabet_exact.mpr (List.mem_flatten.mpr ⟨orig,seen,here⟩)
          exact (Clause.eval_eq_true_iff ..).mpr ⟨v,
            narrowRow_exact.mpr ⟨here,survivors_exact.mpr ⟨live,diff⟩⟩,fit _ List.mem_cons_self⟩
        · obtain ⟨l,atR,on⟩ := covers_exact.mp ready _ (outside_exact.mpr ⟨seen,has⟩)
          exact (Clause.eval_eq_true_iff ..).mpr ⟨l,
            narrowRow_exact.mpr ⟨atR,within (sub on)⟩,fit _ (List.mem_cons_of_mem _ on)⟩
      exact ⟨ans,by simp [CNF.eval_append,valid,rows]⟩
    by_cases on : model x.1 = x.2
    · have before : BinaryClauseMinimum.Model b (x::pool) := ⟨model,base,fun l hl => by
        rcases List.mem_cons.mp hl with rfl | keep
        · exact on
        · exact beq_iff_eq.mp (List.mem_filter.mp keep).2⟩
      obtain ⟨ps,under,ready,works⟩ := cover_extension_of thin ly lz vy vz clear within before forOutside
      rcases works with left | right
      · exact discharge yx hy under ready left
      · exact discharge zx hz under ready right
    · have short : (TwoWay.cut rs x).eval model = true := by
        apply (CNF.eval_eq_true_iff ..).mpr
        intro r hr
        obtain ⟨orig,original,rfl⟩ := List.mem_map.mp hr
        obtain ⟨t,atR,ok⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ original)
        have spare := within (mark original atR (fun eq => on (eq ▸ ok)) ok)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨t,narrowRow_exact.mpr ⟨atR,spare⟩,ok⟩
      exact ⟨model,by simp [CNF.eval_append,base,short]⟩

theorem cut_exact {b rs : CNF Nat} (thin : Binary b) {x y z : Lit} {a c : Clause Nat}
    (yx : y ≠ x) (zx : z ≠ x) (hy : hits rs (y,x) = true) (hz : hits rs (z,x) = true)
    (ly : TwoWay.Lists (build b) (survivors rs x) x y a)
    (lz : TwoWay.Lists (build b) (survivors rs x) x z c)
    (vy : conflict (build b,y,y) = false) (vz : conflict (build b,z,z) = false)
    (clear : clearAcross ((build b,outside rs x),(x,a,c)) = true) :
    (b ++ TwoWay.cut rs x).Satisfiable ↔ (b ++ rs).Satisfiable :=
  cut_exact_of thin yx zx hy hz ly lz vy vz (crossRefuted_of_relaxation thin clear)

theorem chosen_cut_exact {b rs : CNF Nat} (thin : Binary b) {cs : Book} {p : TwoWay.Pair}
    (valid : Correct (build b) rs cs) (found : choose (build b,rs,cs) = some p) :
    (b ++ TwoWay.cut rs p.1.1.2).Satisfiable ↔ (b ++ rs).Satisfiable := by
  obtain ⟨left,right,pass⟩ := choose_some found
  rcases p with ⟨⟨⟨y,x⟩,a⟩,⟨⟨z,w⟩,c⟩⟩
  simp only [gate,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨rfl,_⟩,vy,vz⟩,clear⟩ := pass
  obtain ⟨_,_,ny,hy,leftOK⟩ := valid.1 _ _ left
  obtain ⟨_,_,nz,hz,rightOK⟩ := valid.1 _ _ right
  exact cut_exact thin ny nz hy hz (restricted_blockers leftOK) (restricted_blockers rightOK) vy vz clear

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers
