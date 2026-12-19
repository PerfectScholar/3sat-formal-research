import ResidualGuardedParityDelayedFactoredShare

/-! Run delayed streams over sums of disjoint products, ignoring irrevocably rejecting states. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

open Cofactor (Assignment AgreesOutside)
open Cslib.Logic.PL Cslib.Complexity

abbrev Entry := Joint × Body

def cover (xs : List Entry) (s : Joint) (a : Assignment) : Prop :=
  ∃ z ∈ xs, z.1 = s ∧ Holds z.2 a

theorem cover_singleton (z : Entry) (s : Joint) (a : Assignment) :
    cover [z] s a ↔ z.1 = s ∧ Holds z.2 a := by
  simp [cover]

theorem cover_cons (z : Entry) (zs : List Entry) (s : Joint) (a : Assignment) :
    cover (z::zs) s a ↔ (z.1 = s ∧ Holds z.2 a) ∨ cover zs s a := by
  constructor
  · rintro ⟨out,inside,hq,sat⟩
    rcases List.mem_cons.mp inside with rfl | rest
    · exact .inl ⟨hq,sat⟩
    · exact .inr ⟨out,rest,hq,sat⟩
  · rintro (⟨same,sat⟩ | ⟨out,inside,same,sat⟩)
    · exact ⟨z,List.mem_cons_self,same,sat⟩
    · exact ⟨out,List.mem_cons_of_mem _ inside,same,sat⟩

def insert (cap : Nat) (z : Entry) : List Entry → List Entry
  | [] => [z]
  | q::qs =>
    if q.1 = z.1 then
      match mergeAll cap q.2 z.2 with
      | some body => (q.1,body)::qs
      | none => q :: insert cap z qs
    else q :: insert cap z qs

theorem cover_insert (cap : Nat) (z : Entry) (xs : List Entry) (s : Joint) (a : Assignment) :
    cover (insert cap z xs) s a ↔ (z.1 = s ∧ Holds z.2 a) ∨ cover xs s a := by
  induction xs with
  | nil => simp [insert,cover_cons]
  | cons q qs ih =>
    by_cases same : q.1 = z.1
    · cases combined : mergeAll cap q.2 z.2 with
      | none =>
        rw [insert,ite_eq_left same,combined,cover_cons,ih,cover_cons]
        tauto
      | some body =>
        rw [insert,ite_eq_left same,combined,cover_cons,cover_cons]
        simp only [mergeAll_exact combined,same]
        tauto
    · simp only [insert,ite_eq_right same,cover_cons,ih]
      tauto

def WellFormed (xs : List Entry) : Prop := ∀ z ∈ xs, Valid z.2

theorem insert_valid (cap : Nat) (z : Entry) (xs : List Entry)
    (wellZ : Valid z.2) (wellXs : WellFormed xs) : WellFormed (insert cap z xs) := by
  induction xs with
  | nil =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact wellZ
  | cons q qs ih =>
    have atQ := wellXs q List.mem_cons_self
    have atRest : WellFormed qs := fun p hp => wellXs p (List.mem_cons_of_mem _ hp)
    by_cases same : q.1 = z.1
    · cases combined : mergeAll cap q.2 z.2 with
      | none =>
        rw [insert,ite_eq_left same,combined]
        exact List.forall_mem_cons.mpr ⟨atQ,ih atRest⟩
      | some body =>
        rw [insert,ite_eq_left same,combined]
        exact List.forall_mem_cons.mpr ⟨mergeAll_valid combined atQ wellZ,atRest⟩
    · rw [insert,ite_eq_right same]
      exact List.forall_mem_cons.mpr ⟨atQ,ih atRest⟩

def consolidate (cap : Nat) : List Entry → List Entry
  | [] => []
  | z::zs => insert cap z (consolidate cap zs)

theorem consolidate_exact (cap : Nat) (xs : List Entry) (s : Joint) (a : Assignment) :
    cover (consolidate cap xs) s a ↔ cover xs s a := by
  induction xs with
  | nil => rfl
  | cons z zs ih => rw [consolidate,cover_insert,ih,cover_cons]

theorem consolidate_valid (cap : Nat) (xs : List Entry) (valid : WellFormed xs) :
    WellFormed (consolidate cap xs) := by
  induction xs with
  | nil => exact valid
  | cons z zs ih =>
    exact insert_valid cap z _ (valid z List.mem_cons_self)
      (ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)))

def unconditioned (p : Stage) (z : Entry) : Entry :=
  (step p.1 z.1 false,projectBody (Affine.forget p) z.2)

def conditioned (p : Stage) (z : Entry) (b : Bool) : Entry :=
  (step p.1 z.1 b,projectBody (Affine.forget p) (pinBody p.1.2.1 b z.2))

def successors (p : Stage) (z : Entry) : List Entry :=
  if step p.1 z.1 false = step p.1 z.1 true then [unconditioned p z]
  else [conditioned p z false,conditioned p z true]

theorem successors_valid (p : Stage) (z : Entry) (valid : Valid z.2) :
    WellFormed (successors p z) := by
  intro out ho
  unfold successors at ho
  split at ho
  · obtain rfl := List.mem_singleton.mp ho
    exact projectBody_valid _ _ valid
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl <;> exact projectBody_valid _ _ (pinBody_valid _ _ _ valid)

theorem successors_exact (p : Stage) (z : Entry) (valid : Valid z.2) (s : Joint) (a : Assignment) :
    cover (successors p z) s a ↔
      ∃ b, AgreesOutside (Affine.forget p) b a ∧ Holds z.2 b ∧ step p.1 z.1 (b p.1.2.1) = s := by
  by_cases same : step p.1 z.1 false = step p.1 z.1 true
  · have sameBit (b : Bool) : step p.1 z.1 b = step p.1 z.1 false := by
      cases b
      · rfl
      · exact same.symm
    rw [successors,ite_eq_left same,cover_singleton]
    change (step p.1 z.1 false = s ∧ Holds (projectBody (Affine.forget p) z.2) a) ↔ _
    rw [projectBody_exact _ _ valid]
    constructor
    · rintro ⟨hit,b,agree,old⟩
      exact ⟨b,agree,old,(sameBit _).trans hit⟩
    · rintro ⟨b,agree,old,hit⟩
      exact ⟨(sameBit _).symm.trans hit,b,agree,old⟩
  · have branch (u : Bool) : Holds (conditioned p z u).2 a ↔
        ∃ b, AgreesOutside (Affine.forget p) b a ∧ b p.1.2.1 = u ∧ Holds z.2 b := by
      exact (projectBody_exact _ _ (pinBody_valid _ _ _ valid) a).trans
        (exists_congr (fun b => and_congr_right' (pinBody_exact _ _ _ b)))
    rw [successors,ite_eq_right same,cover_cons,cover_singleton,branch false,branch true]
    constructor
    · rintro (⟨atS,b,agree,bit,h⟩ | ⟨atS,b,agree,bit,h⟩)
      · exact ⟨b,agree,h,by simpa only [conditioned,bit] using atS⟩
      · exact ⟨b,agree,h,by simpa only [conditioned,bit] using atS⟩
    · rintro ⟨b,agree,h,atS⟩
      cases eq : b p.1.2.1
      · exact .inl ⟨by simpa only [conditioned,eq] using atS,b,agree,eq,h⟩
      · exact .inr ⟨by simpa only [conditioned,eq] using atS,b,agree,eq,h⟩

theorem accepts_before (e : Event) (q : Joint) (b : Bool)
    (yes : accepts (step e q b) = true) : accepts q = true := by
  obtain ⟨side,v,mode,last,sign⟩ := e
  obtain ⟨⟨left,priorL⟩,⟨right,priorR⟩⟩ := q
  cases side <;> cases mode <;> cases last <;> simp [step,takeBit,accepts] at yes ⊢ <;> tauto

def candidates (p : Stage) (xs : List Entry) : List Entry :=
  xs.flatMap (successors p)

def advance (cap : Nat) (p : Stage) (xs : List Entry) : List Entry :=
  consolidate cap ((candidates p xs).filter fun z => accepts z.1 && alive z.2)

theorem advance_valid (cap : Nat) (p : Stage) (xs : List Entry) (valid : WellFormed xs) :
    WellFormed (advance cap p xs) := by
  apply consolidate_valid
  intro z hz
  obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp (List.mem_filter.mp hz).1
  exact successors_valid p q (valid q hq) z atQ

theorem advance_image (cap : Nat) (p : Stage) (xs : List Entry) (valid : WellFormed xs)
    (s : Joint) (a : Assignment) (good : accepts s = true) :
    cover (advance cap p xs) s a ↔ ∃ q b, AgreesOutside (Affine.forget p) b a ∧
      cover xs q b ∧ step p.1 q (b p.1.2.1) = s := by
  rw [advance,consolidate_exact]
  constructor
  · rintro ⟨out,hout,hit,sat⟩
    obtain ⟨z,hz,made⟩ := List.mem_flatMap.mp (List.mem_filter.mp hout).1
    obtain ⟨b,agree,holds,atS⟩ := (successors_exact p z (valid z hz) s a).mp ⟨out,made,hit,sat⟩
    exact ⟨z.1,b,agree,⟨z,hz,rfl,holds⟩,atS⟩
  · rintro ⟨_,b,agree,⟨z,hz,rfl,holds⟩,atS⟩
    obtain ⟨out,inSucc,atOut,sat⟩ := (successors_exact p z (valid z hz) s a).mpr ⟨b,agree,holds,atS⟩
    have live : alive out.2 = true := (alive_exact _ (successors_valid p z (valid z hz) out inSucc)).mpr ⟨a,sat⟩
    exact ⟨out,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨z,hz,inSucc⟩,
      Bool.and_eq_true_iff.mpr ⟨atOut.symm ▸ good,live⟩⟩,atOut,sat⟩

def Agrees (xs : List Entry) (ys : List Affine.Piece) : Prop :=
  ∀ s a, accepts s = true → (cover xs s a ↔ Affine.cover ys s a)

theorem agrees_advance (cap : Nat) (p : Stage) (xs : List Entry) (ys : List Affine.Piece)
    (valid : WellFormed xs) (old : Agrees xs ys) : Agrees (advance cap p xs) (Affine.advance p ys) := by
  intro s a good
  rw [advance_image cap p xs valid s a good,Affine.advance_spec]
  constructor
  · rintro ⟨q,b,agree,holds,atS⟩
    have before := accepts_before p.1 q (b p.1.2.1) (atS.symm ▸ good)
    obtain ⟨z,hz,rfl,sat⟩ := (old q b before).mp holds
    exact ⟨z,hz,b,agree,sat,atS⟩
  · rintro ⟨z,hz,b,agree,sat,atS⟩
    have before := accepts_before p.1 z.1 (b p.1.2.1) (atS.symm ▸ good)
    exact ⟨z.1,b,agree,(old z.1 b before).mpr ⟨z,hz,rfl,sat⟩,atS⟩

def reached (cap : Nat) (ss : List Stage) : List Entry :=
  ss.foldl (fun cur p => advance cap p cur) [((start,start),[])]

theorem reached_agrees (cap : Nat) (ss : List Stage) :
    WellFormed (reached cap ss) ∧ Agrees (reached cap ss) (Affine.reached ss) := by
  have fold (xs : List Entry) (ys : List Affine.Piece) (valid : WellFormed xs) (old : Agrees xs ys) :
      WellFormed (ss.foldl (fun cur p => advance cap p cur) xs) ∧
      Agrees (ss.foldl (fun cur p => advance cap p cur) xs) (ss.foldl (fun cur p => Affine.advance p cur) ys) := by
    induction ss generalizing xs ys with
    | nil => exact ⟨valid,old⟩
    | cons p tail ih => exact ih _ _ (advance_valid cap p xs valid) (agrees_advance cap p xs ys valid old)
  apply fold
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    simp [Valid]
  · intro s a _
    simp [cover,Affine.cover,Holds,AffineSystem.Holds]

theorem reached_prefix (cap : Nat) (pre rest : List Event) :
    ∀ s a, accepts s = true →
      (cover (reached cap ((stages [] (pre++rest)).take pre.length)) s a ↔
        ∃ b : Assignment, history pre b = s ∧ ∀ v ∈ pending pre rest, b v = a v) := by
  intro s a yes
  exact ((reached_agrees cap _).2 s a yes).trans (Affine.reached_prefix pre rest s a)

def solve (cap : Nat) (ss : List Event) : Bool :=
  (reached cap (stages [] ss)).any fun z => accepts z.1 && alive z.2

theorem solve_exact (cap : Nat) (ss : List Event) : solve cap ss = Delayed.solve ss := by
  have base := reached_agrees cap (stages [] ss)
  rw [← Affine.solve_exact ss]
  apply Bool.eq_iff_iff.mpr
  simp only [solve,Affine.solve,List.any_eq_true,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨z,hz,accept,live⟩
    obtain ⟨a,sat⟩ := (alive_exact _ (base.1 z hz)).mp live
    obtain ⟨q,hq,atQ,holds⟩ := (base.2 z.1 a accept).mp ⟨z,hz,rfl,sat⟩
    exact ⟨q,hq,atQ.symm ▸ accept,(XORSAT.solve_eq_true_iff q.2).mpr ⟨a,holds⟩⟩
  · rintro ⟨q,hq,accept,live⟩
    obtain ⟨a,holds⟩ := (XORSAT.solve_eq_true_iff q.2).mp live
    obtain ⟨z,hz,atZ,sat⟩ := (base.2 q.1 a accept).mpr ⟨q,hq,rfl,holds⟩
    exact ⟨z,hz,atZ.symm ▸ accept,(alive_exact _ (base.1 z hz)).mpr ⟨a,sat⟩⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.advance_image
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.reached_prefix
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.solve_exact
