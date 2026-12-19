import ResidualSignedAffineStampsNative

/-! Translate updates through the original pivots, then reuse one second
    elimination for all requests against those updates. -/
namespace CanonicalResidual.AffineSharedElimination.Update

open Cslib.Logic.PL Cslib.Complexity
open XORSAT.Dense (System Width dot)
open AffineSharedElimination (Tape scan lift replay residual)

set_option maxHeartbeats 900000

abbrev Book := List Nat × (Tape × Bool)
abbrev Stage := Book × (Tape × Bool)

def prepare (f : XORSAT.System) : Book := (XORSAT.labels f,SignedAffineStamps.certificate f)

def encode (names : List Nat) (e : AffineEquation Nat) : XORSAT.Dense.Row :=
  ⟨names.map (XORSAT.coefficient e.vars),e.rhs⟩

def project (b : Book) (extra : XORSAT.System) : System :=
  extra.map fun e => replay b.2.1 (encode b.1 e)

def install (b : Book) (extra : XORSAT.System) : Stage :=
  (b,scan b.1.length (project b extra))

def accepts (s : Stage) (request : XORSAT.System) : Bool :=
  (s.1.2.2 && s.2.2) &&
    XORSAT.Dense.decide ⟨s.1.1.length,(project s.1 request).map (replay s.2.1)⟩

def Covered (f extra : XORSAT.System) : Prop :=
  ∀ e ∈ extra, e.vars ⊆ XORSAT.labels f

private theorem holds_append (f g : System) (a : List Bool) :
    XORSAT.Dense.Holds (f ++ g) a ↔ XORSAT.Dense.Holds f a ∧ XORSAT.Dense.Holds g a := by
  simp only [XORSAT.Dense.Holds,List.forall_mem_append]

theorem replay_models {n : Nat} {base extra : System} (baseWidth : Width n base)
    (extraWidth : Width n extra) {seed : List Bool} (sized : seed.length = n) :
    XORSAT.Dense.Holds (extra.map (replay (scan n base).1)) seed ↔
      XORSAT.Dense.Holds extra (lift (scan n base).1 seed) := by
  simp only [XORSAT.Dense.Holds,List.forall_mem_map]
  apply forall_congr' fun e => imp_congr_right fun used => ?_
  have value := AffineSharedElimination.replay_exact baseWidth (extraWidth e used) sized
  have zero (q : XORSAT.Dense.Row) (v : List Bool) : dot q.coeffs v = q.rhs ↔ residual q v = false := by
    unfold residual
    cases dot q.coeffs v <;> cases q.rhs <;> decide
  rw [zero,zero,value]

theorem replay_feasible {n : Nat} {base extra : System}
    (baseWidth : Width n base) (extraWidth : Width n extra) :
    (scan n base).2 = true ∧ XORSAT.Dense.Satisfiable n (extra.map (replay (scan n base).1)) ↔
      XORSAT.Dense.Satisfiable n (base ++ extra) := by
  let t := (scan n base).1
  have size : t.length = n := AffineSharedElimination.tape_length ..
  constructor
  · rintro ⟨ok,seed,len,on⟩
    refine ⟨lift t seed,(AffineSharedElimination.lift_length (len.trans size.symm)).trans size,?_⟩
    exact (holds_append ..).mpr ⟨(AffineSharedElimination.scan_lift_iff baseWidth len).mpr ok,
      (replay_models baseWidth extraWidth len).mp on⟩
  · rintro ⟨seed,len,all⟩
    obtain ⟨source,rest⟩ := (holds_append ..).mp all
    have same := AffineSharedElimination.scan_recovers baseWidth len source
    exact ⟨(AffineSharedElimination.scan_lift_iff baseWidth len).mp (same.symm ▸ source),seed,len,
      (replay_models baseWidth extraWidth len).mpr (same.symm ▸ rest)⟩

private theorem encode_width (names : List Nat) (sys : XORSAT.System) :
    Width names.length (sys.map (encode names)) := by
  intro r used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  exact List.length_map _

private theorem projected_width (f extra : XORSAT.System) :
    Width (XORSAT.labels f).length (project (prepare f) extra) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact (AffineSharedElimination.replay_width ..).trans (AffineSharedElimination.tape_length ..)

private theorem dot_map (names : List Nat) (f g : Nat → Bool) :
    dot (names.map f) (names.map g) = (names.map fun v => f v * g v).sum := by
  induction names with
  | nil => rfl
  | cons v ns ih => simp only [List.map_cons,XORSAT.Dense.dot,List.sum_cons,ih]

private theorem sum_single {ns : List Nat} (unique : ns.Nodup) {v : Nat} (seen : v ∈ ns)
    (a : Nat → Bool) :
    (ns.map fun w => (decide (v = w) : Bool) * a w).sum = a v := by
  have bit (w : Nat) : (decide (v = w) : Bool) * a w = if w = v then a w else 0 := by
    by_cases eq : v = w
    · subst w
      simp only [decide_true,ite_true]
      rfl
    · simp only [Ne.symm eq,decide_false,eq,ite_false]
      rfl
  simp_rw [bit]
  rw [← List.sum_toFinset _ unique]
  simp [seen]

private theorem encode_dot {ns : List Nat} (unique : ns.Nodup)
    (e : AffineEquation Nat) (scope : e.vars ⊆ ns) (a : Nat → Bool) :
    dot (encode ns e).coeffs (ns.map a) = (e.vars.map a).sum := by
  rcases e with ⟨vs,sign⟩
  change dot (ns.map (XORSAT.coefficient vs)) (ns.map a) = (vs.map a).sum
  rw [dot_map]
  induction vs with
  | nil => simp [XORSAT.coefficient]
  | cons v rest ih =>
    have seen := scope List.mem_cons_self
    have tail : rest ⊆ ns := fun _ h => scope (List.mem_cons_of_mem _ h)
    simp only [XORSAT.coefficient,List.map_cons,List.sum_cons,add_mul]
    rw [List.sum_map_add,sum_single unique seen]
    exact congrArg (a v + ·) (ih tail)

private theorem encode_holds {f extra : XORSAT.System} (scope : Covered f extra) (a : Nat → Bool) :
    XORSAT.Dense.Holds (extra.map (encode (XORSAT.labels f))) ((XORSAT.labels f).map a) ↔ extra.Holds a := by
  simp only [XORSAT.Dense.Holds,AffineSystem.Holds,List.forall_mem_map]
  apply forall_congr' fun e => imp_congr_right fun used => ?_
  rw [encode_dot (XORSAT.nodup_labels f) e (scope e used)]
  rfl

private theorem decode {ns : List Nat} (unique : ns.Nodup) {seed : List Bool}
    (sized : seed.length = ns.length) : ∃ a : Nat → Bool, ns.map a = seed := by
  induction ns generalizing seed with
  | nil => exact ⟨fun _ => false,(List.length_eq_zero_iff.mp sized).symm⟩
  | cons v rest ih =>
    cases seed with
    | nil => simp at sized
    | cons b bs =>
      obtain ⟨a,ha⟩ := ih (List.nodup_cons.mp unique).2 (Nat.add_right_cancel sized)
      refine ⟨Function.update a v b,?_⟩
      simp only [List.map_cons,Function.update_self,List.cons.injEq,true_and]
      rw [← ha]
      exact List.map_congr_left fun w used =>
        Function.update_of_ne (fun eq : w = v => (List.nodup_cons.mp unique).1 (eq ▸ used)) b a

theorem accepts_exact {f extra request : XORSAT.System}
    (newScope : Covered f extra) (requestScope : Covered f request) :
    accepts (install (prepare f) extra) request = true ↔
      ∃ a : Nat → Bool, f.Holds a ∧ extra.Holds a ∧ request.Holds a := by
  let b := prepare f
  let n := (XORSAT.labels f).length
  let delta := project b extra
  let queries := project b request
  let updated := scan n delta
  have before : Width n (XORSAT.compile f).rows := XORSAT.width_compile f
  have changes : Width n delta := projected_width f extra
  have ask : Width n queries := projected_width f request
  have after : Width n (queries.map (replay updated.1)) := by
    intro r used
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    exact (AffineSharedElimination.replay_width ..).trans (AffineSharedElimination.tape_length ..)
  change (((scan n (XORSAT.compile f).rows).2 && updated.2) &&
    XORSAT.Dense.decide ⟨n,queries.map (replay updated.1)⟩) = true ↔ _
  simp only [Bool.and_eq_true_iff,XORSAT.Dense.decide_eq_true_iff,after,true_and]
  rw [and_assoc]
  change ((scan n (XORSAT.compile f).rows).2 = true ∧
    ((scan n delta).2 = true ∧ XORSAT.Dense.Satisfiable n (queries.map (replay (scan n delta).1)))) ↔ _
  rw [replay_feasible changes ask]
  let requests := (extra ++ request).map (encode b.1)
  have mapped : delta ++ queries = requests.map (replay (scan n (XORSAT.compile f).rows).1) := by
    simp [delta,queries,b,n,project,requests,prepare,SignedAffineStamps.certificate,
      XORSAT.compile,List.map_append,List.map_map,Function.comp_def]
  have requestWidth : Width n requests := encode_width b.1 (extra ++ request)
  rw [mapped,replay_feasible before requestWidth]
  change XORSAT.Dense.Satisfiable n ((XORSAT.compile f).rows ++ requests) ↔ _
  have separated (a : Nat → Bool) : (extra ++ request).Holds a ↔ extra.Holds a ∧ request.Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  constructor
  · rintro ⟨seed,sized,model⟩
    obtain ⟨a,ha⟩ := decode (XORSAT.nodup_labels f) sized
    rw [← ha] at model
    have both := (holds_append ..).mp model
    have whole : Covered f (extra ++ request) := fun e h => (List.mem_append.mp h).elim (newScope e) (requestScope e)
    have rest := (separated a).mp ((encode_holds whole a).mp both.2)
    exact ⟨a,(XORSAT.holds_compile f a).mp both.1,rest.1,rest.2⟩
  · rintro ⟨a,base,more,last⟩
    refine ⟨_, List.length_map _,(holds_append ..).mpr ⟨(XORSAT.holds_compile f a).mpr base,?_⟩⟩
    have whole : Covered f (extra ++ request) := fun e h => (List.mem_append.mp h).elim (newScope e) (requestScope e)
    exact (encode_holds whole a).mpr ((separated a).mpr ⟨more,last⟩)

theorem project_model {f extra : XORSAT.System} (scope : Covered f extra) {a : Nat → Bool}
    (model : f.Holds a) :
    XORSAT.Dense.Holds (project (prepare f) extra) ((XORSAT.labels f).map a) ↔ extra.Holds a := by
  let bits := (XORSAT.labels f).map a
  have sized : bits.length = (XORSAT.labels f).length := List.length_map _
  have kept := AffineSharedElimination.scan_recovers (XORSAT.width_compile f) sized
    ((XORSAT.holds_compile f a).mpr model)
  change lift (scan (XORSAT.labels f).length (XORSAT.compile f).rows).1 bits = bits at kept
  have projected : project (prepare f) extra = (extra.map (encode (XORSAT.labels f))).map
      (replay (scan (XORSAT.labels f).length (XORSAT.compile f).rows).1) := by
    simp only [project,prepare,SignedAffineStamps.certificate,List.map_map,Function.comp_def]
    rfl
  have atModel := replay_models (n := (XORSAT.labels f).length)
    (base := (XORSAT.compile f).rows) (extra := extra.map (encode (XORSAT.labels f))) (seed := bits)
    (XORSAT.width_compile f) (encode_width _ _) sized
  rw [kept] at atModel
  rw [projected]
  exact atModel.trans (encode_holds scope a)

#print axioms project_model

end CanonicalResidual.AffineSharedElimination.Update
