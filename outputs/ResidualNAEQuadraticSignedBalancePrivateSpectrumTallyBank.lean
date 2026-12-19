import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyProjectOrigin

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow TallyRows TallyState Models)
open TallyProject (Valid mass project reachable)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

abbrev rowNames := TallyProject.names

def ValidState (cap : Nat) (s : TallyState) : Prop := ∀ r∈s.2,Valid cap r

def outside (s : TallyState) (r : TallyRow) : List Nat :=
  XORSAT.labels s.1++(s.2.filter fun q=>q != r).flatMap fun q=>rowNames q.1

def hiddenNames (s : TallyState) (r : TallyRow) : List Nat := rowNames (TallyProject.hidden (outside s r) r.1)

theorem hidden_iff (s : TallyState) (r : TallyRow) (x : Nat) :
    x∈hiddenNames s r↔x∈rowNames r.1 ∧ x∉outside s r := by
  constructor
  · intro h
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp h
    have ⟨live,off⟩ := List.mem_filter.mp pm
    exact ⟨List.mem_map_of_mem live,by simpa using off⟩
  · rintro ⟨h,off⟩
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨pm,by simp [off]⟩,rfl⟩

theorem unique_owner (s : TallyState) (r q : TallyRow) (qm : q∈s.2) (x : Nat)
    (xm : x∈hiddenNames s r) (xq : x∈rowNames q.1) : r=q := by
  by_contra ne
  have qne : q≠r := fun e=>ne e.symm
  have present : q∈s.2.filter (fun t=>t != r) := List.mem_filter.mpr ⟨qm,by simp [qne]⟩
  exact ((hidden_iff s r x).mp xm).2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,present,xq⟩))

def projected (cap : Nat) (s : TallyState) (r : TallyRow) : TallyRow := TallyProject.project cap r (outside s r)
def projectAll (cap : Nat) (s : TallyState) : TallyState := (s.1,s.2.map (projected cap s))

theorem project_forward (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool)
    (fit : Models s a) : Models (projectAll cap s) a := by
  refine ⟨fit.1,?_⟩
  intro q qm
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
  exact (TallyProject.local_exact cap r (outside s r) (valid r rm) a).mp ⟨a,fun _ _=>rfl,fit.2 r rm⟩

theorem reconstruct (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool)
    (fit : Models (projectAll cap s) a) :
    ∃ b : Nat→Bool,Models s b ∧ (∀ x,(∀ r∈s.2,x∉hiddenNames s r)→b x=a x) := by
  classical
  have localFit (r : TallyRow) (rm : r∈s.2) :
      ∃ b : Nat→Bool,(∀ x∈outside s r,b x=a x) ∧ Direction.Holds b r :=
    (TallyProject.local_exact cap r (outside s r) (valid r rm) a).mpr (fit.2 _ (List.mem_map_of_mem rm))
  let chosen (r : TallyRow) : Nat→Bool := if rm : r∈s.2 then Classical.choose (localFit r rm) else a
  have chosen_fit (r : TallyRow) (rm : r∈s.2) :
      (∀ x∈outside s r,chosen r x=a x) ∧ Direction.Holds (chosen r) r := by
    simpa [chosen,rm] using Classical.choose_spec (localFit r rm)
  let owner (x : Nat) := s.2.find? (fun r=>(hiddenNames s r).contains x)
  let out (x : Nat) := (owner x).elim (a x) (fun r=>chosen r x)
  have owns (x : Nat) (r : TallyRow) (rm : r∈s.2) (px : x∈hiddenNames s r) : owner x=some r := by
    cases h : owner x with
    | none =>
      have no := List.find?_eq_none.mp h r rm
      rw [List.contains_iff_mem.mpr px] at no
      contradiction
    | some q =>
      have xq : x∈hiddenNames s q := List.contains_iff_mem.mp (List.find?_some (p:=fun r=>(hiddenNames s r).contains x) h)
      rw [unique_owner s q r rm x xq ((hidden_iff s r x).mp px).1]
  have no_owner (x : Nat) (off : ∀ r∈s.2,x∉hiddenNames s r) : out x=a x := by
    cases h : owner x with
    | none => simp [out,h]
    | some r =>
      have rm : r∈s.2 := List.mem_of_find?_eq_some h
      have xm : x∈hiddenNames s r := List.contains_iff_mem.mp (List.find?_some (p:=fun r=>(hiddenNames s r).contains x) h)
      exact (off r rm xm).elim
  refine ⟨out,⟨?_,?_⟩,no_owner⟩
  · intro e em
    have old : e.Holds a := fit.1 e em
    have same : e.vars.map out=e.vars.map a := by
      apply List.map_congr_left
      intro x xm
      apply no_owner
      intro r _ px
      exact ((hidden_iff s r x).mp px).2 (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,em,xm⟩))
    unfold AffineEquation.Holds at old ⊢
    rwa [same]
  · intro r rm
    have agree (p : Weight) (pm : p∈r.1) : out p.1=chosen r p.1 := by
      have xn : p.1∈rowNames r.1 := List.mem_map_of_mem pm
      by_cases px : p.1∈hiddenNames s r
      · simp [out,owns _ r rm px]
      · have ext : p.1∈outside s r := by
          by_contra off
          exact px ((hidden_iff s r p.1).mpr ⟨xn,off⟩)
        have unchanged : out p.1=a p.1 := by
          apply no_owner
          intro q _ pq
          exact px (unique_owner s q r rm p.1 pq xn ▸ pq)
        exact unchanged.trans ((chosen_fit r rm).1 _ ext).symm
    unfold Direction.Holds
    rw [TallyProject.read_agree out (chosen r) r.1 agree]
    exact (chosen_fit r rm).2

theorem project_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Models (projectAll cap s) a)↔∃ a,Models s a := by
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨b,works,_⟩ := reconstruct cap s valid a fit
    exact ⟨b,works⟩
  · rintro ⟨a,fit⟩
    exact ⟨a,project_forward cap s valid a fit⟩

theorem project_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (projectAll cap s) := by
  intro q qm
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
  exact TallyProject.projected_valid cap r (outside s r) (valid r rm)

def normalize (r : TallyRow) : TallyRow :=
  (Direction.direction r.1,Direction.scaledDomain r.2 (Direction.factor r.1))

theorem normalize_exact (r : TallyRow) (a : Nat→Bool) : Direction.Holds a (normalize r)↔Direction.Holds a r := by
  unfold Direction.Holds normalize
  rw [Direction.scaled_domain_exact _ _ _ (Direction.factor_nonzero _),←Direction.read_factor]

theorem normalize_valid (cap : Nat) (r : TallyRow) (valid : Valid cap r) : Valid cap (normalize r) :=
  ⟨(TallyProject.direction_names r.1).nodup_iff.mpr valid.1,(TallyProject.direction_mass r.1).trans valid.2⟩

def normalizeAll (rs : TallyRows) : TallyRows := Direction.fuse (rs.map normalize)

theorem normalize_all_exact (rs : TallyRows) (a : Nat→Bool) :
    (∀ r∈normalizeAll rs,Direction.Holds a r)↔∀ r∈rs,Direction.Holds a r := by
  rw [normalizeAll,Direction.fuse_exact]
  constructor
  · intro fit r rm
    exact (normalize_exact r a).mp (fit _ (List.mem_map_of_mem rm))
  · intro fit q qm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
    exact (normalize_exact r a).mpr (fit r rm)

theorem normalize_all_valid (cap : Nat) (rs : TallyRows) (valid : ∀ r∈rs,Valid cap r) :
    ∀ r∈normalizeAll rs,Valid cap r := by
  intro q qm
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp qm
  obtain ⟨r,rm,eq⟩ := List.mem_map.mp (List.mem_dedup.mp vm)
  obtain ⟨raw,rawm,hr⟩ := List.mem_map.mp rm
  change (rowNames v).Nodup ∧ mass v≤cap
  rw [←eq,←hr]
  exact normalize_valid cap raw (valid raw rawm)

def trimRow (cap : Nat) (r : TallyRow) : TallyRows :=
  let all := reachable cap r.1
  let kept := all.filter r.2.contains
  if all.all r.2.contains then []
  else if kept.isEmpty then [([],[])] else [(r.1,kept)]

theorem trim_row_exact (cap : Nat) (r : TallyRow) (valid : Valid cap r) (a : Nat→Bool) :
    (∀ q∈trimRow cap r,Direction.Holds a q)↔Direction.Holds a r := by
  let all := reachable cap r.1
  let kept := all.filter r.2.contains
  have live : Gram.read a r.1∈all := (TallyProject.reachable_exact cap r.1 valid.1 valid.2 _).mpr ⟨a,rfl⟩
  have retained : Gram.read a r.1∈kept↔Direction.Holds a r := by
    simp [kept,live,Direction.Holds]
  change (∀ q∈(if all.all r.2.contains then [] else
      if kept.isEmpty then [([],[])] else [(r.1,kept)]),Direction.Holds a q)↔Direction.Holds a r
  by_cases full : all.all r.2.contains=true
  · have works : Direction.Holds a r := List.contains_iff_mem.mp (List.all_eq_true.mp full _ live)
    simp [full,works]
  · by_cases empty : kept.isEmpty=true
    · have no : ¬Direction.Holds a r := by
        intro fit
        have h := retained.mpr fit
        rw [List.isEmpty_iff.mp empty] at h
        contradiction
      simp only [ite_eq_right full,ite_eq_left empty]
      constructor
      · intro h
        have impossible := h ([],[]) (by simp)
        simp [Direction.Holds] at impossible
      · intro h
        exact (no h).elim
    · simp only [ite_eq_right full,ite_eq_right empty,List.mem_singleton,forall_eq]
      exact retained

theorem trim_row_valid (cap : Nat) (r : TallyRow) (valid : Valid cap r) : ∀ q∈trimRow cap r,Valid cap q := by
  intro q qm
  simp only [trimRow] at qm
  split at qm
  · contradiction
  · split at qm
    · rcases List.mem_singleton.mp qm with rfl
      simp [Valid,TallyProject.names,mass,Reach.magnitudes]
    · rcases List.mem_singleton.mp qm with rfl
      exact valid

def trimAll (cap : Nat) (rs : TallyRows) : TallyRows := rs.flatMap (trimRow cap)

theorem trim_all_exact (cap : Nat) (rs : TallyRows) (valid : ∀ r∈rs,Valid cap r) (a : Nat→Bool) :
    (∀ r∈trimAll cap rs,Direction.Holds a r)↔∀ r∈rs,Direction.Holds a r := by
  constructor
  · intro h r rm
    exact (trim_row_exact cap r (valid r rm) a).mp (fun q qm=>h q (List.mem_flatMap.mpr ⟨r,rm,qm⟩))
  · intro h q qm
    obtain ⟨r,rm,hit⟩ := List.mem_flatMap.mp qm
    exact (trim_row_exact cap r (valid r rm) a).mpr (h r rm) q hit

theorem trim_all_valid (cap : Nat) (rs : TallyRows) (valid : ∀ r∈rs,Valid cap r) :
    ∀ q∈trimAll cap rs,Valid cap q := by
  intro q qm
  obtain ⟨r,rm,hit⟩ := List.mem_flatMap.mp qm
  exact trim_row_valid cap r (valid r rm) q hit

def step (cap : Nat) (s : TallyState) : TallyState :=
  (s.1,trimAll cap (normalizeAll (projectAll cap s).2))

theorem step_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (step cap s) :=
  trim_all_valid _ _ (normalize_all_valid _ _ (project_valid cap s valid))

theorem step_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Models (step cap s) a)↔∃ a,Models s a := by
  have nvalid := normalize_all_valid cap _ (project_valid cap s valid)
  have same (a : Nat→Bool) : Models (step cap s) a↔Models (projectAll cap s) a :=
    and_congr Iff.rfl ((trim_all_exact cap _ nvalid a).trans (normalize_all_exact _ a))
  exact (exists_congr same).trans (project_exact cap s valid)

#print axioms reconstruct
#print axioms project_exact
#print axioms normalize_all_exact
#print axioms trim_all_exact
#print axioms step_valid
#print axioms step_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank


