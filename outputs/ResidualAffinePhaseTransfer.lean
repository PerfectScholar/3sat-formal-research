import ResidualAffineAdaptiveOrbitNative

/-! Discard a phase when one board-preserving translation transports all its
models to the other phase. Compile the scope tests only when their permissible
masks are exactly the solutions of affine equations. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open AffineClauseVolume (Satisfiable pin_holds)
open BinaryTorsoPath.TwoCut.ScopedFlips (Word Table Scope words words_complete bit shift parity)

local notation "readScope" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict

abbrev Local := Table × Word × Bool
abbrev Form := Word × Bool
abbrev Probe := Query × (Nat × Bool)
abbrev Catalog := List (Scope × Table)

def slots (s : Scope) (v : Nat) : Word := (s.1 == v,s.2.1 == v,s.2.2 == v)

def agrees (marked value : Word) (b : Bool) : Bool :=
  (!marked.1 || value.1 == b) && (!marked.2.1 || value.2.1 == b) &&
    (!marked.2.2 || value.2.2 == b)

theorem agrees_read (s : Scope) (v : Nat) (a : Assignment) (h : a v = b) :
    agrees (slots s v) (readScope s a) b = true := by
  unfold agrees slots BinaryTorsoPath.TwoCut.ScopedFlips.restrict
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq]
  exact ⟨⟨or_iff_not_imp_left.mpr (fun h' => by simpa [not_ne_iff.mp h'] using h),
    or_iff_not_imp_left.mpr (fun h' => by simpa [not_ne_iff.mp h'] using h)⟩,
    or_iff_not_imp_left.mpr (fun h' => by simpa [not_ne_iff.mp h'] using h)⟩

def allowed (t : Local) (d : Word) : Bool :=
  agrees t.2.1 d true && words.all fun w =>
    !(agrees t.2.1 w t.2.2) || !bit t.1 (shift w d) || bit t.1 w

theorem allowed_transport {t : Local} {d w : Word} (ok : allowed t d = true)
    (side : agrees t.2.1 w t.2.2 = true) (clean : bit t.1 w = false) :
    bit t.1 (shift w d) = false := by
  have verified := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 w (words_complete w)
  simpa [side,clean] using verified

def forms : List Form := words.flatMap fun n => [(n,false),(n,true)]

theorem forms_complete (r : Form) : r ∈ forms := by
  rcases r with ⟨n,b⟩
  exact List.mem_flatMap.mpr ⟨n,words_complete n,by cases b <;> simp⟩

def fits (rows : List Form) (d : Word) : Bool := rows.all fun r => parity r.1 d == r.2

def consequences (t : Local) : List Form :=
  forms.filter fun r => words.all fun d => !allowed t d || parity r.1 d == r.2

theorem consequences_contain {t : Local} {d : Word} (ok : allowed t d = true) :
    fits (consequences t) d = true := by
  apply List.all_eq_true.mpr
  intro r used
  have accepted := List.all_eq_true.mp (List.mem_filter.mp used).2 d (words_complete d)
  simpa [ok] using accepted

def affine (t : Local) : Bool := words.all fun d => !(fits (consequences t) d) || allowed t d

theorem affine_exact (t : Local) : affine t = true ↔ ∀ d, fits (consequences t) d = allowed t d := by
  constructor
  · intro verified d
    have h := List.all_eq_true.mp verified d (words_complete d)
    cases target : allowed t d with
    | false => simpa [target] using h
    | true => simpa only [target] using consequences_contain target
  · intro exactness
    unfold affine
    apply List.all_eq_true.mpr
    intro d _
    rw [exactness]
    cases allowed t d <;> rfl

theorem affine_iff_representable (t : Local) :
    affine t = true ↔ ∃ rows : List Form, ∀ d, fits rows d = allowed t d := by
  refine ⟨fun h => ⟨_,(affine_exact t).mp h⟩,?_⟩
  rintro ⟨rows,exactness⟩
  apply (affine_exact t).mpr
  intro d
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun fit => ?_,fun good => consequences_contain good⟩
  rw [← exactness]
  apply List.all_eq_true.mpr
  intro r used
  have implied : r ∈ consequences t := List.mem_filter.mpr ⟨forms_complete r,by
    apply List.all_eq_true.mpr
    intro x _
    cases live : allowed t x with
    | false => simp
    | true =>
      have accepted : fits rows x = true := (exactness x).trans live
      simpa [live] using List.all_eq_true.mp accepted r used⟩
  exact List.all_eq_true.mp fit r implied

def localRows (t : Local) : List Form :=
  if affine t then consequences t else [((false,false,false),true)]

theorem localRows_exact (t : Local) (d : Word) :
    fits (localRows t) d = true ↔ affine t = true ∧ allowed t d = true := by
  cases h : affine t with
  | false => simp [localRows,h,fits,parity]
  | true => simpa only [localRows,h,ite_true,true_and] using
      Eq.to_iff (congrArg (· = true) ((affine_exact t).mp h d))

theorem affine_xor_three {t : Local} (h : affine t = true) {x y z : Word}
    (hx : allowed t x = true) (hy : allowed t y = true) (hz : allowed t z = true) :
    allowed t (shift (shift x y) z) = true := by
  have fitsShift (r : Form) (x y z : Word)
      (hx : parity r.1 x = r.2) (hy : parity r.1 y = r.2) (hz : parity r.1 z = r.2) :
      parity r.1 (shift (shift x y) z) = r.2 := by
    have linear (n a b : Word) : parity n (shift a b) = (parity n a ^^ parity n b) := by
      obtain ⟨i,j,k⟩ := n; obtain ⟨p,q,r⟩ := a; obtain ⟨s,t,u⟩ := b
      cases i <;> cases j <;> cases k <;> cases p <;> cases q <;> cases r <;>
        cases s <;> cases t <;> cases u <;> decide
    rw [linear,linear,hx,hy,hz]
    cases r.2 <;> rfl
  rw [← (affine_exact t).mp h]
  apply List.all_eq_true.mpr
  intro r hr
  exact beq_iff_eq.mpr (fitsShift r x y z
    (beq_iff_eq.mp (List.all_eq_true.mp (consequences_contain hx) r hr))
    (beq_iff_eq.mp (List.all_eq_true.mp (consequences_contain hy) r hr))
    (beq_iff_eq.mp (List.all_eq_true.mp (consequences_contain hz) r hr)))

theorem projected_xor_three {F : Equations} {s : Scope} {x y z : Word}
    (hx : ∃ a : Assignment, F.Holds a ∧ readScope s a = x)
    (hy : ∃ a : Assignment, F.Holds a ∧ readScope s a = y)
    (hz : ∃ a : Assignment, F.Holds a ∧ readScope s a = z) :
    ∃ a : Assignment, F.Holds a ∧ readScope s a = shift (shift x y) z := by
  obtain ⟨a,ha,readA⟩ := hx
  obtain ⟨b,hb,readB⟩ := hy
  obtain ⟨c,hc,readC⟩ := hz
  let ans := FlipNormalization.xor (FlipNormalization.xor a b) c
  have vote : F.Holds ans := by
    intro e used
    change ((e.vars.map fun v => (a v + b v) + c v).sum : Bool) = e.rhs
    rw [List.sum_map_add,List.sum_map_add,ha e used,hb e used,hc e used]
    cases e.rhs <;> rfl
  refine ⟨ans,vote,?_⟩
  change shift (shift (readScope s a) (readScope s b)) (readScope s c) = _
  rw [readA,readB,readC]

def condition (f : CNF Nat) (choice : Nat × Bool) (s : Scope) : Local :=
  (BinaryTorsoPath.TwoCut.ScopedFlips.tableAt f s,slots s choice.1,choice.2)

def affineRow (s : Scope) (r : Form) : Eqn :=
  ⟨(BinaryTorsoPath.TwoCut.ScopedFlips.equation s r.1).vars,r.2⟩

theorem affineRow_exact (s : Scope) (r : Form) (d : Assignment) :
    (affineRow s r).Holds d ↔ parity r.1 (readScope s d) = r.2 := by
  have h := BinaryTorsoPath.TwoCut.ScopedFlips.equation_exact s r.1 d
  change (((BinaryTorsoPath.TwoCut.ScopedFlips.equation s r.1).vars.map d).sum : Bool) = false ↔ _ at h
  change (((BinaryTorsoPath.TwoCut.ScopedFlips.equation s r.1).vars.map d).sum : Bool) = r.2 ↔ _
  rcases r with ⟨n,b⟩
  cases b
  · exact h
  · change ((List.map d (BinaryTorsoPath.TwoCut.ScopedFlips.equation s n).vars).sum = false ↔
      parity n (readScope s d) = false) at h
    cases x : (List.map d (BinaryTorsoPath.TwoCut.ScopedFlips.equation s n).vars).sum <;>
      cases y : parity n (readScope s d) <;> simp_all

def catalog (f : CNF Nat) : Catalog :=
  (BinaryTorsoPath.TwoCut.ScopedFlips.scopeList f).map fun s =>
    (s,BinaryTorsoPath.TwoCut.ScopedFlips.tableAt f s)

def scopeRows (p : Scope × Table) (choice : Nat × Bool) : Equations :=
  (localRows (p.2,slots p.1 choice.1,choice.2)).map (affineRow p.1)

def compileCatalog (tables : Catalog) (choice : Nat × Bool) : Equations :=
  tables.flatMap fun p => scopeRows p choice

def compile (f : CNF Nat) (choice : Nat × Bool) : Equations :=
  compileCatalog (catalog f) choice

theorem compile_exact (f : CNF Nat) (choice : Nat × Bool) (d : Assignment) :
    (compile f choice).Holds d ↔ ∀ s ∈ BinaryTorsoPath.TwoCut.ScopedFlips.scopeList f,
      affine (condition f choice s) = true ∧ allowed (condition f choice s) (readScope s d) = true := by
  simp only [compile,compileCatalog,catalog,List.flatMap_map,AffineSystem.Holds,
    List.forall_mem_flatMap,scopeRows,List.forall_mem_map,affineRow_exact,condition]
  simp only [← localRows_exact,fits,List.all_eq_true,beq_iff_eq]

def maskSystem (tables : Catalog) (F : Equations) (c : Nat × Bool) : Equations :=
  pin (c.1,true) :: (Orbit.kernel F ++ compileCatalog tables c)

def maskBoard (p : Probe) : Equations :=
  maskSystem (catalog (Orbit.pad p.1.2)) p.1.1 p.2

def detects (p : Probe) : Bool :=
  BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad p.1.2) && XORSAT.solve (maskBoard p)

theorem detects_exact (p : Probe) : detects p = true ↔
    BinaryTorsoPath.TwoCut.ScopedFlips.Width (Orbit.pad p.1.2) ∧ ∃ d : Assignment,
    d p.2.1 = true ∧ (Orbit.kernel p.1.1).Holds d ∧
      ∀ s ∈ BinaryTorsoPath.TwoCut.ScopedFlips.scopeList (Orbit.pad p.1.2),
        affine (condition (Orbit.pad p.1.2) p.2 s) = true ∧
          allowed (condition (Orbit.pad p.1.2) p.2 s) (readScope s d) = true := by
  simp only [detects,Bool.and_eq_true,BinaryTorsoPath.TwoCut.ScopedFlips.width_exact,XORSAT.solve_eq_true_iff]
  change (_ ∧ ∃ d, AffineSystem.Holds
    (pin (p.2.1,true) :: (Orbit.kernel p.1.1 ++ compile (Orbit.pad p.1.2) p.2)) d) ↔ _
  simp only [AffineClauseVolume.cons_holds,AffineTriangularPivots.append_holds,compile_exact]

theorem transport_mask {q : Query} {v : Nat} {b : Bool} {d : Assignment}
    (width : BinaryTorsoPath.TwoCut.ScopedFlips.Width (Orbit.pad q.2))
    (value : d v = true) (kernel : (Orbit.kernel q.1).Holds d)
    (tables : ∀ s ∈ BinaryTorsoPath.TwoCut.ScopedFlips.scopeList (Orbit.pad q.2),
      allowed (condition (Orbit.pad q.2) (v,b) s) (readScope s d) = true)
    {a : Assignment} (board : q.1.Holds a) (model : q.2.eval a = true) (side : a v = b) :
    (pinState q v (!b)).1.Holds (FlipNormalization.xor a d) ∧
      q.2.eval (FlipNormalization.xor a d) = true := by
  have moved := AffineTriangularPivots.xor_board board (fun e used =>
    kernel ⟨e.vars,false⟩ (List.mem_map_of_mem used))
  refine ⟨(pinState_holds ..).mpr ⟨?_,moved⟩,?_⟩
  · change (a v ^^ d v) = !b
    rw [side,value]
    cases b <;> rfl
  · rw [← Orbit.pad_eval]
    apply (BinaryTorsoPath.TwoCut.ScopedFlips.eval_scopes width _).mpr
    intro s hs
    have good := (BinaryTorsoPath.TwoCut.ScopedFlips.eval_scopes width a).mp
      ((Orbit.pad_eval _ _).trans model) s hs
    exact allowed_transport (tables s hs) (agrees_read s v a side) good

theorem transport {q : Query} {v : Nat} {b : Bool} (cert : detects (q,(v,b)) = true)
    {a : Assignment} (board : q.1.Holds a) (model : q.2.eval a = true) (side : a v = b) :
    ∃ d : Assignment, (pinState q v (!b)).1.Holds (FlipNormalization.xor a d) ∧
      q.2.eval (FlipNormalization.xor a d) = true := by
  obtain ⟨width,d,value,kernel,tables⟩ := (detects_exact _).mp cert
  exact ⟨d,transport_mask width value kernel (fun s used => (tables s used).2) board model side⟩

theorem retain_sat {q : Query} {v : Nat} {b : Bool} (cert : detects (q,(v,b)) = true) :
    Satisfiable (pinState q v (!b)) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,board,formula⟩
    exact ⟨a,((pinState_holds ..).mp board).2,formula⟩
  · rintro ⟨a,board,formula⟩
    by_cases h : a v = b
    · obtain ⟨d,moved,good⟩ := transport cert board formula h
      exact ⟨FlipNormalization.xor a d,moved,good⟩
    · have opposite : a v = !b := by cases h' : a v <;> cases b <;> simp_all
      exact ⟨a,(pinState_holds ..).mpr ⟨opposite,board⟩,formula⟩

def choices (q : Query) : List (Nat × Bool) := (labels q).flatMap fun v => [(v,false),(v,true)]

theorem choices_mem (q : Query) (c : Nat × Bool) : c ∈ choices q ↔ c.1 ∈ labels q := by
  constructor
  · intro used
    obtain ⟨v,seen,either⟩ := List.mem_flatMap.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at either
    rcases either with eq | eq <;> rw [eq] <;> exact seen
  · rcases c with ⟨v,b⟩
    intro used
    exact List.mem_flatMap.mpr ⟨v,used,by cases b <;> simp⟩

def cutBoard (tables : Catalog) (F : Equations) (c : Nat × Bool) : Equations :=
  if XORSAT.solve (maskSystem tables F c) then pin (c.1,!c.2) :: F else F

theorem cutBoard_sat {f : CNF Nat} (shape : BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad f) = true)
    (F : Equations) (c : Nat × Bool) :
    Satisfiable (cutBoard (catalog (Orbit.pad f)) F c,f) ↔ Satisfiable (F,f) := by
  cases h : XORSAT.solve (maskSystem (catalog (Orbit.pad f)) F c) with
  | false => simp [cutBoard,h]
  | true =>
    have cert : detects ((F,f),c) = true := Bool.and_eq_true_iff.mpr ⟨shape,h⟩
    simpa only [cutBoard,h,ite_true,pinState] using retain_sat cert

theorem sweep_sat {f : CNF Nat} (shape : BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad f) = true)
    (F : Equations) (cs : List (Nat × Bool)) :
    Satisfiable (cs.foldl (cutBoard (catalog (Orbit.pad f))) F,f) ↔ Satisfiable (F,f) := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,ih]
    exact cutBoard_sat shape F c

theorem mask_antitone {F G : Equations} (inc : F ⊆ G) (tables : Catalog) (c : Nat × Bool)
    (checked : XORSAT.solve (maskSystem tables G c) = true) :
    XORSAT.solve (maskSystem tables F c) = true := by
  obtain ⟨d,hd⟩ := (XORSAT.solve_eq_true_iff _).mp checked
  obtain ⟨phase,parts⟩ := (AffineClauseVolume.cons_holds _ _).mp hd
  obtain ⟨kernel,localRows⟩ := (AffineTriangularPivots.append_holds _ _ _).mp parts
  have smaller : (Orbit.kernel F).Holds d := by
    intro e used
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp used
    exact kernel _ (List.mem_map_of_mem (inc member))
  exact (XORSAT.solve_eq_true_iff _).mpr ⟨d,(AffineClauseVolume.cons_holds _ _).mpr
    ⟨phase,(AffineTriangularPivots.append_holds _ _ _).mpr ⟨smaller,localRows⟩⟩⟩

theorem cutBoard_keeps (tables : Catalog) (F : Equations) (c : Nat × Bool) :
    F ⊆ cutBoard tables F c := by
  intro e used
  unfold cutBoard
  split
  · exact List.mem_cons_of_mem _ used
  · exact used

theorem cutBoard_closed (tables : Catalog) (F : Equations) (c : Nat × Bool) :
    XORSAT.solve (maskSystem tables (cutBoard tables F c) c) = false := by
  cases checked : XORSAT.solve (maskSystem tables F c) with
  | false => simp only [cutBoard,checked,Bool.false_eq_true,ite_false]
  | true =>
    simp only [cutBoard,checked,ite_true]
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨d,hd⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    obtain ⟨flips,parts⟩ := (AffineClauseVolume.cons_holds _ _).mp hd
    have kernel := ((AffineTriangularPivots.append_holds _ _ _).mp parts).1
    have head : pin (c.1,false) ∈ Orbit.kernel (pin (c.1,!c.2) :: F) := List.mem_cons_self
    have fixed := (pin_holds _ _).mp (kernel _ head)
    exact Bool.false_ne_true (fixed.symm.trans flips)

theorem sweep_keeps (tables : Catalog) (F : Equations) (cs : List (Nat × Bool)) :
    F ⊆ cs.foldl (cutBoard tables) F := by
  induction cs generalizing F with
  | nil => exact fun _ h => h
  | cons c cs ih =>
    intro e used
    exact ih _ (cutBoard_keeps tables F c used)

theorem sweep_closed (tables : Catalog) (F : Equations) (cs : List (Nat × Bool)) (c : Nat × Bool)
    (seen : c ∈ cs) : XORSAT.solve (maskSystem tables (cs.foldl (cutBoard tables) F) c) = false := by
  induction cs generalizing F with
  | nil => exact (List.not_mem_nil seen).elim
  | cons first rest ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · apply Bool.eq_false_iff.mpr
      intro reopened
      have before := mask_antitone (sweep_keeps tables (cutBoard tables F c) rest) tables c reopened
      exact Bool.false_ne_true ((cutBoard_closed tables F c).symm.trans before)
    · exact ih _ later

theorem sweep_stable (tables : Catalog) (F : Equations) (cs : List (Nat × Bool))
    (closed : ∀ c ∈ cs, XORSAT.solve (maskSystem tables F c) = false) :
    cs.foldl (cutBoard tables) F = F := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons,cutBoard,closed c List.mem_cons_self,Bool.false_eq_true,ite_false]
    exact ih (fun u used => closed u (List.mem_cons_of_mem _ used))

private theorem sweep_names (tables : Catalog) (ns : List Nat) (F : Equations) (cs : List (Nat × Bool))
    (base : XORSAT.labels F ⊆ ns) (listed : ∀ c ∈ cs, c.1 ∈ ns) :
    XORSAT.labels (cs.foldl (cutBoard tables) F) ⊆ ns := by
  induction cs generalizing F with
  | nil => exact base
  | cons c cs ih =>
    apply ih _ _ (fun v used => listed v (List.mem_cons_of_mem _ used))
    intro v hv
    unfold cutBoard at hv
    split at hv
    · obtain ⟨e,he,used⟩ := XORSAT.mem_labels.mp hv
      rcases List.mem_cons.mp he with rfl | earlier
      · change v ∈ [c.1] at used
        rw [List.mem_singleton.mp used]
        exact listed c List.mem_cons_self
      · exact base (XORSAT.mem_labels.mpr ⟨e,earlier,used⟩)
    · exact base hv

def reduce (q : Query) : Query :=
  let f := Orbit.pad q.2
  if BinaryTorsoPath.TwoCut.ScopedFlips.width f then
    ((choices q).foldl (cutBoard (catalog f)) q.1,q.2)
  else q

theorem reduce_sat (q : Query) : Satisfiable (reduce q) ↔ Satisfiable q := by
  cases h : BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad q.2) with
  | false => simp [reduce,h]
  | true => simpa only [reduce,h,ite_true] using sweep_sat h q.1 (choices q)

theorem reduce_idempotent (q : Query) : reduce (reduce q) = reduce q := by
  cases h : BinaryTorsoPath.TwoCut.ScopedFlips.width (Orbit.pad q.2) with
  | false => have same : reduce q = q := by simp [reduce,h]
             exact congrArg reduce same
  | true =>
    let tables := catalog (Orbit.pad q.2)
    let F := (choices q).foldl (cutBoard tables) q.1
    have moved : reduce q = (F,q.2) := by simp [reduce,h,F,tables]
    rw [moved]
    have again : reduce (F,q.2) = ((choices (F,q.2)).foldl (cutBoard tables) F,q.2) := by
      simp only [reduce,h,ite_true,tables]
    rw [again]
    have base : XORSAT.labels q.1 ⊆ labels q := fun _ used =>
      List.mem_dedup.mpr (List.mem_append_left _ used)
    have names := sweep_names tables (labels q) q.1 (choices q) base (fun c seen => (choices_mem q c).mp seen)
    have newLabels : labels (F,q.2) ⊆ labels q := by
      intro v seen
      rcases List.mem_append.mp (List.mem_dedup.mp seen) with inBoard | inCNF
      · exact names inBoard
      · exact List.mem_dedup.mpr (List.mem_append_right _ inCNF)
    apply congrArg (fun f => (f,q.2))
    exact sweep_stable tables F _ fun c used =>
      sweep_closed tables q.1 (choices q) c ((choices_mem q c).mpr (newLabels ((choices_mem (F,q.2) c).mp used)))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer
