import ResidualPhaseChoiceHellyProductRawProjection
import ResidualPhaseChoiceHellyProductDistinctRoute

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.Chain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open AffineCertificate (Gate equation)
open PhaseJoin

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def gatesFrom (start x y : Nat) : List Nat → List Gate
  | [] => []
  | [z] => [(x,y,z,true)]
  | z::w::rest => (x,y,start,false) :: gatesFrom (start+1) start z (w::rest)
termination_by structural rest => rest

def chain (start : Nat) : List Nat → List Gate
  | x::y::rest => gatesFrom start x y rest
  | _ => []

def cursor (start : Nat) (vars : List Nat) : Nat := start + (vars.length - 3)

def encode (start : Nat) : XORSAT.System → List Gate
  | [] => []
  | e::es => chain start e.vars ++ encode (cursor start e.vars) es

def endAt (start : Nat) : XORSAT.System → Nat
  | [] => start
  | e::es => endAt (cursor start e.vars) es

def Parity (vars : List Nat) (a : Nat → Bool) : Bool := (vars.map a).sum

private theorem holds_cons {e : AffineEquation Nat} {es : XORSAT.System} {a : Nat → Bool} :
    AffineSystem.Holds (e::es) a ↔ e.Holds a ∧ es.Holds a := by
  simp only [AffineSystem.Holds,List.mem_cons]
  exact ⟨fun h => ⟨h _ (.inl rfl),fun r hr => h r (.inr hr)⟩,
    fun ⟨first,rest⟩ r hr => hr.elim (fun eq => eq ▸ first) (rest r)⟩

private theorem holds_append (es ds : XORSAT.System) (a : Nat → Bool) :
    AffineSystem.Holds (es ++ ds) a ↔ es.Holds a ∧ ds.Holds a := by
  simp only [AffineSystem.Holds,List.mem_append]
  exact ⟨fun h => ⟨fun r hr => h r (.inl hr),fun r hr => h r (.inr hr)⟩,
    fun ⟨left,right⟩ r hr => hr.elim (left r) (right r)⟩

private theorem parity_agrees {vs : List Nat} {a b : Nat → Bool}
    (agree : ∀ v ∈ vs, b v = a v) : Parity vs b = Parity vs a :=
  congrArg List.sum (List.map_congr_left agree)

private theorem parity_merge_iff (x y t tail : Bool) (gate : x + (y + t) = false) :
    t + tail = true ↔ x + (y + tail) = true := by
  cases x <;> cases y <;> cases t <;> cases tail <;> simp_all [Bool.add_eq_xor]

private theorem gate_merge (x y : Bool) : x + (y + (x+y)) = false := by
  cases x <;> cases y <;> decide

private theorem tail_bounded {n x y z w : Nat} {rest : List Nat}
    (bound : ∀ v ∈ x::y::z::w::rest, v < n) :
    ∀ v ∈ n::z::w::rest, v < n+1 := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | ht
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (bound v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))

private theorem cursor_step (n x y z w : Nat) (ws : List Nat) :
    cursor n (x::y::z::w::ws) = cursor (n+1) (n::z::w::ws) := by
  simp only [cursor,List.length_cons]
  omega

private theorem gates_last_bound (vs : List Nat) (n x y : Nat)
    (bound : ∀ v ∈ x::y::vs, v < n) {g : Gate} (used : g ∈ gatesFrom n x y vs) :
    ∀ v ∈ (equation g).vars, v < cursor n (x::y::vs) := by
  induction vs generalizing n x y with
  | nil => exact (List.not_mem_nil used).elim
  | cons z rest ih =>
    cases rest with
    | nil =>
      have e : (x,y,z,true) = g := (List.mem_singleton.mp (by simpa only [gatesFrom] using used)).symm
      subst g
      simpa [cursor, equation] using bound
    | cons w ws =>
      simp only [gatesFrom,List.mem_cons] at used
      rcases used with rfl | ht
      · intro v hv
        change v ∈ [x,y,n] at hv
        have width : n < cursor n (x::y::z::w::ws) := by simp [cursor]
        rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hv :
          v = x ∨ v = y ∨ v = n) with rfl | rfl | rfl
        · exact (bound v (by simp)).trans width
        · exact (bound v (by simp)).trans width
        · exact width
      · rw [cursor_step]
        exact ih (n+1) n z (tail_bounded bound) ht

private theorem chain_last_bound (n : Nat) (vs : List Nat)
    (bound : ∀ v ∈ vs, v < n) {g : Gate} (used : g ∈ chain n vs) :
    ∀ v ∈ (equation g).vars, v < cursor n vs := by
  rcases vs with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · exact (List.not_mem_nil used).elim
  · exact (List.not_mem_nil used).elim
  · exact gates_last_bound rest n x y bound used

private theorem gates_exact (vs : List Nat) (n x y : Nat) (wide : 0 < vs.length)
    (bound : ∀ v ∈ x::y::vs, v < n) (a : Nat → Bool) :
    Parity (x::y::vs) a = true ↔
      ∃ b : Nat → Bool, (∀ v < n, b v = a v) ∧ AffineSystem.Holds ((gatesFrom n x y vs).map equation) b := by
  induction vs generalizing n x y a with
  | nil => exact (Nat.not_lt_zero _ wide).elim
  | cons z rest ih =>
    cases rest with
    | nil =>
        simp only [gatesFrom,List.map_cons,List.map_nil,holds_cons]
        constructor
        · intro yes
          exact ⟨a,fun _ _ => rfl,yes,fun _ h => (List.not_mem_nil h).elim⟩
        · rintro ⟨b,agree,yes,_⟩
          exact (parity_agrees (fun v hv => agree v (bound v hv))).symm.trans yes
    | cons w ws =>
        have hx := bound x (by simp)
        have hy := bound y (by simp)
        have smaller := ih (n+1) n z (by simp) (tail_bounded bound)
        simp only [gatesFrom,List.map_cons,holds_cons]
        constructor
        · intro yes
          let updated := Function.update a n (a x + a y)
          have old (v : Nat) (hv : v < n) : updated v = a v := Function.update_of_ne hv.ne ..
          have atAux : updated n = a x + a y := Function.update_self ..
          have tailSame : Parity (z::w::ws) updated = Parity (z::w::ws) a :=
            parity_agrees (fun v hv => old v (bound v (by simp [hv])))
          have okay : Parity (n::z::w::ws) updated = true := by
            change updated n + Parity (z::w::ws) updated = true
            rw [atAux,tailSame]
            exact (parity_merge_iff _ _ _ _ (gate_merge (a x) (a y))).mpr yes
          obtain ⟨b,agree,rest⟩ := (smaller updated).mp okay
          refine ⟨b,fun v hv => (agree v (by omega)).trans (old v hv),?_,rest⟩
          change b x + (b y + (b n + 0)) = false
          rw [add_zero,agree x (by omega),agree y (by omega),agree n (by omega),old x hx,old y hy,atAux]
          exact gate_merge (a x) (a y)
        · rintro ⟨b,agree,first,rest⟩
          have tail : Parity (n::z::w::ws) b = true :=
            (smaller b).mpr ⟨b,fun _ _ => rfl,rest⟩
          change b n + Parity (z::w::ws) b = true at tail
          change b x + (b y + (b n + 0)) = false at first
          rw [add_zero] at first
          exact (parity_agrees (fun v hv => agree v (bound v hv))).symm.trans
            ((parity_merge_iff _ _ _ _ first).mp tail)

private theorem chain_exact (n : Nat) (vs : List Nat) (wide : 3 ≤ vs.length)
    (bound : ∀ v ∈ vs, v < n) (a : Nat → Bool) :
    Parity vs a = true ↔
      ∃ b : Nat → Bool, (∀ v < n, b v = a v) ∧ AffineSystem.Holds ((chain n vs).map equation) b := by
  rcases vs with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · contradiction
  · contradiction
  · apply gates_exact rest n x y (by simp only [List.length_cons] at wide; omega) bound a

def OddWide (sys : XORSAT.System) : Prop :=
  ∀ e ∈ sys, e.rhs = true ∧ 3 ≤ e.vars.length

private def Below (sys : XORSAT.System) (n : Nat) : Prop :=
  ∀ e ∈ sys, ∀ v ∈ e.vars, v < n

private theorem cursor_ge (n : Nat) (vs : List Nat) : n ≤ cursor n vs :=
  Nat.le_add_right _ _

private theorem below_tail {e : AffineEquation Nat} {es : XORSAT.System} {n : Nat}
    (bound : Below (e::es) n) : Below es (cursor n e.vars) :=
  fun r hr v hv => (bound r (List.mem_cons_of_mem _ hr) v hv).trans_le (cursor_ge n _)

private theorem encode_exact (sys : XORSAT.System) (n : Nat)
    (legal : OddWide sys) (bound : Below sys n) (a : Nat → Bool) :
    sys.Holds a ↔ ∃ b : Nat → Bool, (∀ v < n, b v = a v) ∧ AffineSystem.Holds ((encode n sys).map equation) b := by
  induction sys generalizing n a with
  | nil => exact ⟨fun h => ⟨a,fun _ _ => rfl,h⟩,fun _ e he => (List.not_mem_nil he).elim⟩
  | cons e es ih =>
    obtain ⟨rhs,length⟩ := legal e List.mem_cons_self
    have tailLegal : OddWide es := fun r hr => legal r (List.mem_cons_of_mem _ hr)
    have limit := bound e List.mem_cons_self
    have split := chain_exact n e.vars length limit
    simp only [encode,List.map_append,holds_append,holds_cons]
    constructor
    · rintro ⟨first,tail⟩
      have eq : Parity e.vars a = true := first.trans rhs
      obtain ⟨b,read,one⟩ := (split a).mp eq
      have later : AffineSystem.Holds es b := by
        intro r hr
        apply (parity_agrees fun v hv => read v (bound r (List.mem_cons_of_mem _ hr) v hv)).trans
        exact tail r hr
      obtain ⟨c,stay,follow⟩ := (ih _ tailLegal (below_tail bound) b).mp later
      refine ⟨c,fun v hv => (stay v (hv.trans_le (cursor_ge n _))).trans (read v hv),?_,follow⟩
      intro r hr
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
      exact (parity_agrees fun v hv => stay v (chain_last_bound n e.vars limit hg v hv)).trans
        (one _ (List.mem_map_of_mem hg))
    · rintro ⟨b,agree,one,rest⟩
      have eEq : Parity e.vars a = true := (split a).mpr ⟨b,agree,one⟩
      have tail : AffineSystem.Holds es b := (ih _ tailLegal (below_tail bound) b).mpr ⟨b,fun _ _ => rfl,rest⟩
      exact ⟨eEq.trans rhs.symm,fun r hr =>
        (parity_agrees fun v hv => agree v (bound r (List.mem_cons_of_mem _ hr) v hv)).symm.trans (tail r hr)⟩

private theorem gates_length (vs : List Nat) (n x y : Nat) : (gatesFrom n x y vs).length = vs.length := by
  induction vs generalizing n x y with
  | nil => rfl
  | cons z rest ih =>
    cases rest with
    | nil => rfl
    | cons w ws => simp only [gatesFrom,List.length_cons,ih]

theorem chain_length (n : Nat) (vs : List Nat) :
    (chain n vs).length = vs.length - 2 := by
  rcases vs with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · rfl
  · rfl
  · simp only [chain,gates_length,List.length_cons]
    omega

open BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
open DemandRadius (Job)

def startAt (job : Job) : Nat :=
  (((job.1.flatMap AffineEquation.vars) ++ job.2.vars).max?.getD 0)+1

private theorem start_board (job : Job) : Below job.1 (startAt job) := by
  intro e he v hv
  apply Nat.lt_succ_of_le
  exact List.le_max?_getD_of_mem (List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hv⟩))

private theorem start_base (job : Job) : ∀ v ∈ job.2.vars, v < startAt job :=
  fun _ hv => Nat.lt_succ_of_le (List.le_max?_getD_of_mem (List.mem_append_right _ hv))

def rawSource (job : Job) : CNF Nat := AffineScopedImage.reify (encode (startAt job) job.1) job.2

theorem raw_source_exact (job : Job) (legal : OddWide job.1) (a : Nat → Bool) :
    job.1.Holds a ∧ job.2.eval a = true ↔
      ∃ b : Nat → Bool, (∀ v < startAt job, b v = a v) ∧ (rawSource job).eval b = true := by
  rw [encode_exact job.1 (startAt job) legal (start_board job) a]
  constructor
  · rintro ⟨⟨b,same,rows⟩,base⟩
    refine ⟨b,same,(AffineScopedImage.reify_eval ..).mpr ⟨rows,?_⟩⟩
    exact (CNF.eval_congr (fun v hv => same v (start_base job v hv))).trans base
  · rintro ⟨b,same,model⟩
    have ⟨rows,base⟩ := (AffineScopedImage.reify_eval (encode (startAt job) job.1) job.2 b).mp model
    exact ⟨⟨b,same,rows⟩,(CNF.eval_congr (fun v hv => same v (start_base job v hv))).symm.trans base⟩

theorem raw_satisfiable_iff (job : Job) (legal : OddWide job.1) :
    (rawSource job).Satisfiable ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨a,(raw_source_exact job legal a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (raw_source_exact job legal a).mp model
    exact ⟨b,yes⟩

private abbrev Reader := (Bool × List Nat) × XORSAT.System

private def readGate (s : Reader) (e : AffineEquation Nat) : Reader :=
  match e.vars with
  | [x,y,z] =>
    let revNames := if s.1.1 then y::s.1.2 else y::x::s.1.2
    if e.rhs then ((false,[]),⟨(z::revNames).reverse,true⟩::s.2)
    else ((true,revNames),s.2)
  | _ => s

private theorem read_gates (vs : List Nat) (n x y : Nat) (nonempty : 0 < vs.length)
    (started : Bool) (revNames : List Nat) (out : XORSAT.System) :
    ((gatesFrom n x y vs).map equation).foldl readGate ((started,revNames),out) =
      ((false,[]),⟨revNames.reverse ++ (if started then y::vs else x::y::vs),true⟩::out) := by
  induction vs generalizing n x y started revNames with
  | nil => contradiction
  | cons z rest ih =>
    cases rest with
    | nil => cases started <;> simp [gatesFrom,readGate,equation,List.append_assoc]
    | cons w ws =>
      have tail (b : Bool) (rs : List Nat) :=
        ih (n+1) n z (by simp) b rs
      cases started <;> simp [gatesFrom,readGate,equation,tail,List.append_assoc]

private theorem read_chain (n : Nat) (vs : List Nat) (wide : 3 ≤ vs.length) (out : XORSAT.System) :
    ((chain n vs).map equation).foldl readGate ((false,[]),out) = ((false,[]),⟨vs,true⟩::out) := by
  rcases vs with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · contradiction
  · contradiction
  · simpa only [chain,Bool.false_eq_true,ite_false,List.reverse_nil,List.nil_append] using
      read_gates rest n x y (by simp only [List.length_cons] at wide; omega) false [] out

private theorem read_encode (sys : XORSAT.System) (n : Nat) (legal : OddWide sys) (out : XORSAT.System) :
    ((encode n sys).map equation).foldl readGate ((false,[]),out) = ((false,[]),sys.reverse ++ out) := by
  induction sys generalizing n out with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨bit,width⟩ := legal e List.mem_cons_self
    simp only [encode,List.map_append,List.foldl_append,read_chain n e.vars width]
    rw [ih _ (fun r hr => legal r (List.mem_cons_of_mem _ hr))]
    have eq : (⟨e.vars,true⟩ : AffineEquation Nat) = e := by cases e; simp_all
    simp only [eq,List.reverse_cons,List.append_assoc,List.singleton_append]

private def onePerGate : XORSAT.System → XORSAT.System
  | e::_::_::_::rest => e::onePerGate rest
  | _ => []

private theorem one_repeated (gs : List Gate) :
    onePerGate (AffineScopedImage.repeated gs) = gs.map equation := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simpa [AffineScopedImage.repeated,List.replicate_succ,onePerGate] using (congrArg (equation g :: ·) ih)

def readSource (raw : CNF Nat) : Job :=
  let sys := onePerGate (AffineCertificate.extract raw)
  (((sys.foldl readGate ((false,[]),[])).2).reverse,raw.filter fun r => decide (r.length ≤ 2))

private theorem short_gate_source (gs : List Gate) {base : CNF Nat} (thin : ∀ r ∈ base, r.length ≤ 2) :
    (AffineScopedImage.reify gs base).filter (fun r => decide (r.length ≤ 2)) = base := by
  have noGate : (gs.flatMap AffineCertificate.rows).filter (fun r => decide (r.length ≤ 2)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨⟨x,y,z,b⟩,_,used⟩ := List.mem_flatMap.mp hr
    simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> exact (by decide : ¬ decide (3 ≤ 2) = true)
  rw [AffineScopedImage.reify,List.filter_append,noGate,List.nil_append]
  exact List.filter_eq_self.mpr (fun r hr => decide_eq_true (thin r hr))

theorem read_raw_source (job : Job) (legal : OddWide job.1) (thin : ∀ r ∈ job.2,r.length ≤ 2) :
    readSource (rawSource job) = job := by
  unfold readSource rawSource
  rw [AffineScopedImage.extract_reify _ _ thin,one_repeated]
  dsimp only
  rw [read_encode _ _ legal,short_gate_source _ thin]
  simp only [List.append_nil,List.reverse_reverse,Prod.mk.eta]

def checkSource (raw : CNF Nat) : Option Job :=
  let job := readSource raw
  if (job.1.all fun e => e.rhs && decide (3 ≤ e.vars.length)) && decide (rawSource job = raw) then
    some job
  else none

theorem check_raw_source (job : Job) (legal : OddWide job.1) (thin : ∀ r ∈ job.2,r.length ≤ 2) :
    checkSource (rawSource job) = some job := by
  have check : (job.1.all fun e => e.rhs && decide (3 ≤ e.vars.length)) = true :=
    List.all_eq_true.mpr fun e he => Bool.and_eq_true_iff.mpr ⟨(legal e he).1,decide_eq_true (legal e he).2⟩
  simp only [checkSource,read_raw_source job legal thin,check,decide_true,Bool.and_self,ite_true]

theorem check_source_exact {raw : CNF Nat} {job : Job} (hit : checkSource raw = some job) :
    raw.Satisfiable ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true := by
  simp only [checkSource] at hit
  split at hit
  · next pass =>
    have eqJob := Option.some.inj hit
    subst job
    obtain ⟨odd,eq⟩ := Bool.and_eq_true_iff.mp pass
    have legal : OddWide (readSource raw).1 := fun e he =>
      let checked := Bool.and_eq_true_iff.mp (List.all_eq_true.mp odd e he)
      ⟨checked.1,of_decide_eq_true checked.2⟩
    exact (Iff.of_eq (congrArg CNF.Satisfiable (of_decide_eq_true eq).symm)).trans
      (raw_satisfiable_iff _ legal)
  · contradiction

private theorem encode_length (sys : XORSAT.System) (n : Nat) :
    (encode n sys).length = (sys.map fun e => e.vars.length - 2).sum := by
  induction sys generalizing n with
  | nil => rfl
  | cons e es ih => simp only [encode,List.length_append,chain_length,ih,List.map_cons,List.sum_cons]

theorem raw_source_length (job : Job) :
    (rawSource job).length = 4 * (job.1.map fun e => e.vars.length - 2).sum + job.2.length := by
  have gateLength (gs : List Gate) : (gs.flatMap AffineCertificate.rows).length = 4*gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have four (g : Gate) : (AffineCertificate.rows g).length = 4 := by rcases g with ⟨x,y,z,b⟩; rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,four,ih]
      omega
  simp only [rawSource,AffineScopedImage.reify,List.length_append,gateLength,encode_length]

theorem source_width (job : Job) (thin : ∀ r ∈ job.2,r.length ≤ 2) :
    ∀ r ∈ rawSource job,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with added | old
  · obtain ⟨⟨x,y,z,b⟩,_,seen⟩ := List.mem_flatMap.mp added
    simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl <;> exact Nat.le_refl 3
  · exact (thin r old).trans (Nat.le_succ 2)

private theorem end_at_eq (sys : XORSAT.System) (n : Nat) :
    endAt n sys = n + (sys.map fun e => e.vars.length - 3).sum := by
  induction sys generalizing n with
  | nil => rfl
  | cons e es ih => simp only [endAt,ih,cursor,List.map_cons,List.sum_cons,Nat.add_assoc]

private theorem end_at_ge (sys : XORSAT.System) (n : Nat) : n ≤ endAt n sys := by
  rw [end_at_eq]
  exact Nat.le_add_right _ _

private theorem encoded_bound (sys : XORSAT.System) (n : Nat) (bound : Below sys n)
    {g : Gate} (hg : g ∈ encode n sys) : ∀ v ∈ (equation g).vars,v < endAt n sys := by
  induction sys generalizing n with
  | nil => exact (List.not_mem_nil hg).elim
  | cons e es ih =>
    rcases List.mem_append.mp hg with first | later
    · exact fun v hv =>
        (chain_last_bound n e.vars (bound e List.mem_cons_self) first v hv).trans_le (end_at_ge es _)
    · exact ih (cursor n e.vars) (below_tail bound) later

private theorem gate_names {g : Gate} {r : Clause Nat} (used : r ∈ AffineCertificate.rows g)
    {l : Literal Nat} (live : l ∈ r) : l.1 ∈ (equation g).vars := by
  rcases g with ⟨x,y,z,b⟩
  simp only [AffineCertificate.rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live <;>
    rcases live with rfl | rfl | rfl <;> simp [equation]

theorem raw_source_names (job : Job) :
    ∀ v ∈ (rawSource job).vars,
      v < startAt job + (job.1.map fun e => e.vars.length - 3).sum := by
  intro v used
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  rw [← end_at_eq]
  rcases List.mem_append.mp hr with gates | base
  · obtain ⟨g,hg,inside⟩ := List.mem_flatMap.mp gates
    exact encoded_bound _ _ (start_board job) hg v (gate_names inside (l := (v,s)) hl)
  · exact (start_base job v (CNF.mem_vars.mpr ⟨r,base,s,hl⟩)).trans_le (end_at_ge _ _)

theorem raw_source_bits (job : Job) (thin : ∀ r ∈ job.2,r.length ≤ 2) :
    (encCNF (rawSource job)).length ≤
      (rawSource job).length * (24 * (encNat (endAt (startAt job) job.1)).length + 31) := by
  let b := (encNat (endAt (startAt job) job.1)).length
  let litCode := encPair encNat encBool
  let rowCode := encList litCode
  have rows (r : Clause Nat) (used : r ∈ rawSource job) : (rowCode r).length ≤ 12*b+15 := by
    have each (l : Literal Nat) (live : l ∈ r) : (litCode l).length ≤ 2*b+2 := by
      have name := raw_source_names job l.1 (CNF.mem_vars.mpr ⟨r,used,l.2,live⟩)
      rw [← end_at_eq] at name
      have bits := length_encNat_mono name.le
      change (encNat l.1).length ≤ b at bits
      simp only [litCode,length_encPair,encBool_apply,List.length_singleton]
      omega
    have cost := (length_encList_le litCode r each).trans
      (Nat.mul_le_mul_right (2*(2*b+2)+1) (source_width job thin r used))
    change (rowCode r).length ≤ _ at cost
    omega
  change (encList rowCode (rawSource job)).length ≤ _
  exact (length_encList_le rowCode _ rows).trans (Nat.mul_le_mul_left _ (by omega))

open ProductCoverage
open ProductCoverage.Barrier

private theorem nonempty_domain {f : CNF Nat} {r : ChoicePair.Domain} (hr : r ∈ rows f) : r.1 ≠ [] := by
  rcases List.mem_cons.mp hr with rfl | later
  · simp [pivot,privateVals]
  rcases List.mem_append.mp later with ha | ext
  · simp only [anchorRows,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  · obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp ext
    simp [variableRow]

theorem distinct_entry_odd_wide (f : CNF Nat) : OddWide (DistinctEntry.job f).1 := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  refine ⟨rfl,?_⟩
  have nonempty := nonempty_domain hr
  generalize eq : r.1 = ls
  cases ls with
  | nil => exact (nonempty eq).elim
  | cons l rest =>
    simp [DistinctEntry.demand,DistinctEntry.words,eq,DistinctEntry.copies,DistinctEntry.offsets]

theorem distinct_entry_from_raw (f : CNF Nat) :
    checkSource (rawSource (DistinctEntry.job (padded f))) = some (DistinctEntry.job (padded f)) :=
  check_raw_source _ (distinct_entry_odd_wide _) (fun _ => DistinctEntry.base_binary)

theorem distinct_entry_raw_probe_declines {solve : DemandRadius.Functional.ResidualSolver}
    (sound : DemandRadius.Functional.Correct solve) (f : CNF Nat) :
    (checkSource (rawSource (DistinctEntry.job (padded f)))).bind
      (DemandRadius.Functional.probeUsing solve) = none := by
  rw [distinct_entry_from_raw]
  exact DistinctEntry.image_probe_declines_of_sound sound f

private def fourJob : Job := ([RawWidth.four],[])

private def swapped : CNF Nat :=
  match rawSource fourJob with
  | x::y::rs => y::x::rs
  | rs => rs

theorem swapped_eval (a : Nat → Bool) : swapped.eval a = (rawSource fourJob).eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  have perm : swapped.Perm (rawSource fourJob) := by
    change (rawSource fourJob)[1]! :: (rawSource fourJob)[0]! :: (rawSource fourJob).drop 2 |>.Perm
      (rawSource fourJob)
    exact List.Perm.swap _ _ _
  simp only [perm.mem_iff]

theorem swapped_declined : checkSource swapped = none := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth.Chain

