import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyProjectOrigin

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow TallyRows)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

abbrev Entry := Int×Int×List Int
abbrev Entries := List Entry
abbrev Data := Vector×Vector×Entries

def accepts (es : Entries) (t h : Int) : Bool :=
  es.all fun e=>e.2.2.contains (e.1*t+e.2.1*h)

def Holds (d : Data) (a : Nat→Bool) : Prop :=
  accepts d.2.2 (Gram.read a d.1) (Gram.read a d.2.1)=true

def permits (es : Entries) (hs : List Int) (t : Int) : Bool :=
  hs.any fun h=>accepts es t h

def project (cap : Nat) (d : Data) : TallyRow :=
  (d.1,(TallyProject.box cap).filter (permits d.2.2 (TallyProject.reachable cap d.2.1)))

def Valid (cap : Nat) (outside : List Nat) (d : Data) : Prop :=
  TallyProject.mass d.1≤cap ∧ TallyProject.mass d.2.1≤cap ∧
  (TallyProject.names d.2.1).Nodup ∧
  (∀ p∈d.1,p.1∈outside) ∧ (∀ p∈d.2.1,p.1∉outside)

/-- All constraints share two scalar tallies. Existentially eliminating the second
    uses its attainable sums once for the entire bank. -/
theorem local_exact (cap : Nat) (outside : List Nat) (d : Data) (valid : Valid cap outside d) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x∈outside,b x=a x) ∧ Holds d b)↔Direction.Holds a (project cap d) := by
  obtain ⟨pubBound,hidBound,hidUnique,pubScope,hidScope⟩ := valid
  change _↔Gram.read a d.1∈(TallyProject.box cap).filter (permits d.2.2 (TallyProject.reachable cap d.2.1))
  constructor
  · rintro ⟨b,same,fit⟩
    have live := (TallyProject.reachable_exact cap d.2.1 hidUnique hidBound _).mpr ⟨b,rfl⟩
    have agree := TallyProject.read_agree b a d.1 (fun p pm=>same _ (pubScope p pm))
    have works : accepts d.2.2 (Gram.read a d.1) (Gram.read b d.2.1)=true := by
      unfold Holds at fit
      rwa [agree] at fit
    refine List.mem_filter.mpr ⟨(TallyProject.box_exact cap _).mpr ((TallyProject.read_bound d.1 a).trans
      (by exact_mod_cast pubBound)),?_⟩
    exact List.any_eq_true.mpr ⟨Gram.read b d.2.1,live,works⟩
  · intro hit
    obtain ⟨_,fits⟩ := List.mem_filter.mp hit
    obtain ⟨z,zm,ok⟩ := List.any_eq_true.mp fits
    obtain ⟨b,read⟩ := (TallyProject.reachable_exact cap d.2.1 hidUnique hidBound z).mp zm
    let out (x : Nat) := if x∈outside then a x else b x
    have pubAgree (p : Weight) (pm : p∈d.1) : out p.1=a p.1 := by simp [out,pubScope p pm]
    have hidAgree (p : Weight) (pm : p∈d.2.1) : out p.1=b p.1 := by simp [out,hidScope p pm]
    refine ⟨out,fun x xm=>by simp [out,xm],?_⟩
    unfold Holds
    rw [TallyProject.read_agree out a d.1 pubAgree,TallyProject.read_agree out b d.2.1 hidAgree,read]
    exact ok

theorem domain_bound (cap : Nat) (d : Data) : (project cap d).2.length≤2*cap+1 := by
  unfold project TallyProject.box
  exact (List.length_filter_le _ _).trans_eq (by simp)

abbrev Axis := Vector×Int
abbrev Report := Axis×Axis×List Int
abbrev Reports := List Report

def axis (v : Vector) : Axis :=
  let key := Direction.direction v
  (key,if key.isEmpty then 0 else Direction.factor v)

theorem axis_read (v : Vector) (a : Nat→Bool) :
    Gram.read a v=(axis v).2*Gram.read a (axis v).1 := by
  unfold axis
  have eq := Direction.read_factor v a
  by_cases zero : (Direction.direction v).isEmpty=true
  · simp [List.isEmpty_iff.mp zero,Gram.read] at eq ⊢
    exact eq
  · simpa [zero] using eq

theorem axis_nodup (v : Vector) (nd : (TallyProject.names v).Nodup) :
    (TallyProject.names (axis v).1).Nodup := (TallyProject.direction_names v).nodup_iff.mpr nd

theorem axis_mass (v : Vector) : TallyProject.mass (axis v).1≤TallyProject.mass v :=
  TallyProject.direction_mass v

theorem axis_scope (v : Vector) (p : Weight) (pm : p∈(axis v).1) : p.1∈TallyProject.names v :=
  (TallyProject.direction_names v).mem_iff.mp (List.mem_map_of_mem pm)

def report (outside : List Nat) (r : TallyRow) : Report :=
  (axis (TallyProject.publicPart outside r.1),axis (TallyProject.hidden outside r.1),r.2)

def chooseKey (vs : List Vector) : Vector := (vs.filter fun v=> !v.isEmpty).headD []

theorem choose_mem (vs : List Vector) (nonempty : chooseKey vs≠[]) : chooseKey vs∈vs := by
  unfold chooseKey at nonempty ⊢
  generalize h : vs.filter (fun v=> !v.isEmpty)=hits at nonempty ⊢
  cases hits with
  | nil => contradiction
  | cons v vs' =>
    have hit : v∈vs.filter (fun v=> !v.isEmpty) := by rw [h]; exact List.mem_cons_self
    exact (List.mem_filter.mp hit).1

def compatible (key : Vector) (r : Axis) : Bool := r.1.isEmpty || r.1==key

def reportFits (p h : Vector) (r : Report) : Bool := compatible p r.1 && compatible h r.2.1

def entry (r : Report) : Entry := (r.1.2,r.2.1.2,r.2.2)

def compile (outside : List Nat) (rs : TallyRows) : Option Data :=
  let rows := rs.map (report outside)
  let p := chooseKey (rows.map fun r=>r.1.1)
  let h := chooseKey (rows.map fun r=>r.2.1.1)
  if rows.all (reportFits p h) then some (p,h,rows.map entry) else none

theorem axis_compatible (v key : Vector) (a : Nat→Bool) (fit : compatible key (axis v)=true) :
    Gram.read a v=(axis v).2*Gram.read a key := by
  have eq := axis_read v a
  have branches : (axis v).1.isEmpty=true ∨ (axis v).1=key := by simpa [compatible,beq_iff_eq] using fit
  rcases branches with empty|same
  · have zero : (axis v).2=0 := by
      change (if (Direction.direction v).isEmpty then 0 else Direction.factor v)=0
      rw [ite_eq_left (show (Direction.direction v).isEmpty=true from empty)]
    rw [zero,zero_mul] at eq ⊢
    exact eq
  · rwa [same] at eq

theorem report_exact (outside : List Nat) (r : TallyRow) (p h : Vector) (a : Nat→Bool)
    (fit : reportFits p h (report outside r)=true) :
    Direction.Holds a r↔(entry (report outside r)).2.2.contains
      ((entry (report outside r)).1*Gram.read a p+(entry (report outside r)).2.1*Gram.read a h)=true := by
  have both := Bool.and_eq_true_iff.mp fit
  have e1 := axis_compatible (TallyProject.publicPart outside r.1) p a both.1
  have e2 := axis_compatible (TallyProject.hidden outside r.1) h a both.2
  unfold Direction.Holds
  rw [TallyProject.split_read outside r.1,e1,e2]
  exact List.contains_iff_mem.symm

theorem compile_exact (outside : List Nat) (rs : TallyRows) (d : Data) (hit : compile outside rs=some d) (a : Nat→Bool) :
    Holds d a↔∀ r∈rs,Direction.Holds a r := by
  let rows := rs.map (report outside)
  let p := chooseKey (rows.map fun r=>r.1.1)
  let h := chooseKey (rows.map fun r=>r.2.1.1)
  change (if rows.all (reportFits p h) then some (p,h,rows.map entry) else none)=some d at hit
  by_cases yes : rows.all (reportFits p h)=true
  · rw [ite_eq_left yes] at hit
    have eq : (p,h,rows.map entry)=d := Option.some.inj hit
    rw [←eq]
    have fits (r : TallyRow) (rm : r∈rs) : reportFits p h (report outside r)=true :=
      List.all_eq_true.mp yes _ (List.mem_map_of_mem rm)
    unfold Holds accepts
    constructor
    · intro ok r rm
      have em : entry (report outside r)∈rows.map entry := List.mem_map_of_mem (List.mem_map_of_mem rm)
      exact (report_exact outside r p h a (fits r rm)).mpr (List.all_eq_true.mp ok _ em)
    · intro ok
      apply List.all_eq_true.mpr
      intro e em
      obtain ⟨r,rm,rfl⟩ := List.mem_map.mp em
      obtain ⟨raw,rawm,rfl⟩ := List.mem_map.mp rm
      exact (report_exact outside raw p h a (fits raw rawm)).mp (ok raw rawm)
  · rw [ite_eq_right yes] at hit
    contradiction

theorem choose_scope_bound (cap : Nat) (outside : List Nat) (rs : TallyRows)
    (valid : ∀ r∈rs,TallyProject.Valid cap r) (isPublic : Bool) :
    let v := chooseKey ((rs.map (report outside)).map fun r=>if isPublic then r.1.1 else r.2.1.1)
    TallyProject.mass v≤cap ∧ (TallyProject.names v).Nodup ∧
    (∀ p∈v,if isPublic then p.1∈outside else p.1∉outside) := by
  let v := chooseKey ((rs.map (report outside)).map fun r=>if isPublic then r.1.1 else r.2.1.1)
  change TallyProject.mass v≤cap ∧ (TallyProject.names v).Nodup ∧
    (∀ p∈v,if isPublic then p.1∈outside else p.1∉outside)
  by_cases empty : v=[]
  · simp only [empty]
    simp [TallyProject.mass,TallyProject.names,Reach.magnitudes]
  · obtain ⟨r,rm,eq⟩ := List.mem_map.mp (choose_mem _ empty)
    obtain ⟨raw,rawm,rfl⟩ := List.mem_map.mp rm
    let part := if isPublic then TallyProject.publicPart outside raw.1 else TallyProject.hidden outside raw.1
    change (if isPublic then (report outside raw).1.1 else (report outside raw).2.1.1)=v at eq
    have same : (axis part).1=v := by cases isPublic <;> simpa only [part,report,Bool.false_eq_true,ite_false,ite_true] using eq
    have sub : part.Sublist raw.1 := by cases isPublic <;> exact List.filter_sublist
    rw [←same]
    refine ⟨(axis_mass part).trans ((TallyProject.mass_sublist sub).trans (valid raw rawm).2),
      axis_nodup part ((sub.map Prod.fst).nodup (valid raw rawm).1),?_⟩
    intro p pm
    have inPart := axis_scope part p pm
    obtain ⟨w,wm,e⟩ := List.mem_map.mp inPart
    cases isPublic
    · have off := (List.mem_filter.mp wm).2
      simpa [←e] using off
    · have on := (List.mem_filter.mp wm).2
      exact by simpa [←e] using List.contains_iff_mem.mp on

theorem compile_valid (cap : Nat) (outside : List Nat) (rs : TallyRows) (d : Data)
    (valid : ∀ r∈rs,TallyProject.Valid cap r) (hit : compile outside rs=some d) : Valid cap outside d ∧ (TallyProject.names d.1).Nodup := by
  let rows := rs.map (report outside)
  let p := chooseKey (rows.map fun r=>r.1.1)
  let h := chooseKey (rows.map fun r=>r.2.1.1)
  change (if rows.all (reportFits p h) then some (p,h,rows.map entry) else none)=some d at hit
  by_cases yes : rows.all (reportFits p h)=true
  · rw [ite_eq_left yes] at hit
    have eq : (p,h,rows.map entry)=d := Option.some.inj hit
    rw [←eq]
    have pub : TallyProject.mass p≤cap ∧ (TallyProject.names p).Nodup ∧ ∀ w∈p,w.1∈outside :=
      choose_scope_bound cap outside rs valid true
    have hid : TallyProject.mass h≤cap ∧ (TallyProject.names h).Nodup ∧ ∀ w∈h,w.1∉outside :=
      choose_scope_bound cap outside rs valid false
    exact ⟨⟨pub.1,hid.1,hid.2.1,pub.2.2,hid.2.2⟩,pub.2.1⟩
  · rw [ite_eq_right yes] at hit
    contradiction

def reduce (cap : Nat) (outside : List Nat) (rs : TallyRows) : Option TallyRow :=
  (compile outside rs).map (project cap)

theorem reduce_exact (cap : Nat) (outside : List Nat) (rs : TallyRows) (q : TallyRow)
    (valid : ∀ r∈rs,TallyProject.Valid cap r) (hit : reduce cap outside rs=some q) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x∈outside,b x=a x) ∧ ∀ r∈rs,Direction.Holds b r)↔Direction.Holds a q := by
  cases h : compile outside rs with
  | none => simp [reduce,h] at hit
  | some d =>
    have eq : project cap d=q := by simpa [reduce,h] using hit
    rw [←eq,←local_exact cap outside d (compile_valid cap outside rs d valid h).1 a]
    exact exists_congr (fun b=>and_congr_right (fun _=>(compile_exact outside rs d h b).symm))

#print axioms local_exact
#print axioms domain_bound
#print axioms compile_exact
#print axioms compile_valid
#print axioms reduce_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle
