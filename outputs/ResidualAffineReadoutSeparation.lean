import ResidualAffinePhaseMaskFactorsNative
import ResidualSignedAffineStampsNative

/-! The reduced coordinate equations reveal exactly the variable ties needed
for an affine product decomposition. The coefficients are read from one tape. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open TwoTerminal (Names)
open XORSAT.Dense (dot)
open AffineSharedElimination (Tape replay residual)
open SignedAffineStamps (Stamp Stamps unit stamp certificate stamps analyze)

def support (ns : Names) (coeffs : List Bool) : Names :=
  ((ns.zip coeffs).filter Prod.snd).map Prod.fst

theorem support_mem {ns : Names} {coeffs : List Bool} {w : Nat} :
    w ∈ support ns coeffs ↔ ∃ i : Nat, ns[i]? = some w ∧ coeffs[i]? = some true := by
  constructor
  · intro used
    obtain ⟨⟨v,b⟩,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨paired,trueBit⟩ := List.mem_filter.mp seen
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp paired
    obtain ⟨name,bit⟩ := List.getElem?_zip_eq_some.mp slot
    exact ⟨i,name,by simpa only [show b = true from trueBit] using bit⟩
  · rintro ⟨i,name,bit⟩
    exact List.mem_map.mpr ⟨(w,true),List.mem_filter.mpr
      ⟨List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨name,bit⟩),rfl⟩,rfl⟩

theorem support_sublist (ns : Names) (coeffs : List Bool) : (support ns coeffs).Sublist ns := by
  induction ns generalizing coeffs with
  | nil => simp [support]
  | cons v ns ih =>
    cases coeffs with
    | nil => simp [support]
    | cons b bs =>
      cases b
      · exact (ih bs).cons v
      · exact (ih bs).cons_cons v

theorem dot_support (ns : Names) (cs : List Bool) (a : Assignment) :
    dot cs (ns.map a) = ((support ns cs).map a).sum := by
  induction ns generalizing cs with
  | nil => cases cs <;> rfl
  | cons v ns ih =>
    cases cs with
    | nil => rfl
    | cons b cs =>
      cases b <;> simp [dot,support,ih,Bool.zero_eq_false] <;> cases a v <;> rfl

def equation (ns : Names) (s : Stamp) : Eqn := ⟨s.1 :: support ns s.2.coeffs,s.2.rhs⟩

theorem equation_exact (ns : Names) (s : Stamp) (a : Assignment) :
    (equation ns s).Holds a ↔ residual s.2 (ns.map a) = a s.1 := by
  change a s.1 + ((support ns s.2.coeffs).map a).sum = s.2.rhs ↔ dot s.2.coeffs (ns.map a) + s.2.rhs = a s.1
  rw [dot_support]
  generalize a s.1 = b
  generalize ((support ns s.2.coeffs).map a).sum = r
  cases b <;> cases r <;> cases s.2.rhs <;> decide

def board (F : Equations) : Equations :=
  let data := analyze F
  if data.1 then data.2.map (equation (XORSAT.labels F)) else [⟨[],true⟩]

theorem board_rows {F : Equations} (live : XORSAT.Satisfiable F) : board F = (XORSAT.labels F).map
    (fun v => equation (XORSAT.labels F) (stamp (certificate F).1 (XORSAT.labels F) v)) := by
  have on : (analyze F).1 = true := (SignedAffineStamps.analyze_live F).mpr live
  have onTape : (certificate F).2 = true := on
  simp [board,analyze,onTape,stamps,List.map_map,Function.comp_def]

theorem board_exact (F : Equations) (a : Assignment) : (board F).Holds a ↔ F.Holds a := by
  by_cases live : (analyze F).1 = true
  · have tapeLive : (certificate F).2 = true := live
    have rows := board_rows ((SignedAffineStamps.analyze_live F).mp live)
    rw [rows]
    constructor
    · intro laws
      obtain ⟨b,valid,agree⟩ := SignedAffineStamps.seed_model F tapeLive
        (seed := (XORSAT.labels F).map a) (List.length_map _)
      have read (v : Nat) (used : v ∈ XORSAT.labels F) : a v = b v :=
        ((equation_exact _ _ a).mp (laws _ (List.mem_map_of_mem used))).symm.trans (agree v used)
      intro e he
      unfold AffineEquation.Holds
      rw [List.map_congr_left (g := b) (fun v hv => read v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))]
      exact valid e he
    · intro ha e he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      exact (equation_exact _ _ a).mpr (SignedAffineStamps.stamp_value F ha hv)
  · have no : ¬ XORSAT.Satisfiable F := fun h => live ((SignedAffineStamps.analyze_live F).mpr h)
    have absurd : ¬ AffineSystem.Holds ([⟨[],true⟩] : Equations) a := by
      intro model
      have bad : false = true := model _ List.mem_cons_self
      exact Bool.false_ne_true bad
    simp [board,live,absurd,show ¬F.Holds a from fun h => no ⟨a,h⟩]

theorem replay_free {t : Tape} {q : XORSAT.Dense.Row} {i : Nat}
    (one : (replay t q).coeffs[i]? = some true) : t[i]? = some none := by
  induction t generalizing i q with
  | nil => simp [replay] at one
  | cons p t ih =>
    cases i with
    | zero =>
      cases p with
      | none => rfl
      | some r => simp [replay] at one
    | succ i =>
      apply ih (q := p.elim (AffineSharedElimination.dropHead q) (fun r => XORSAT.Dense.clear r q))
      simpa only [replay,List.getElem?_cons_succ] using one

theorem lift_free {t : Tape} {bits : List Bool} (len : bits.length = t.length) {i : Nat}
    (free : t[i]? = some none) : (AffineSharedElimination.lift t bits)[i]? = bits[i]? := by
  induction t generalizing bits i with
  | nil => simp at free
  | cons p t ih =>
    cases bits with
    | nil => simp at len
    | cons b tail =>
      cases i with
      | zero =>
        have eq : p = none := Option.some.inj free
        subst p
        rfl
      | succ i =>
        simpa only [AffineSharedElimination.lift,AffineSharedElimination.expand,List.getElem?_cons_succ]
          using ih (Nat.add_right_cancel len) (show t[i]? = some none from free)

private theorem dot_comm (xs ys : List Bool) : dot xs ys = dot ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [dot,mul_comm,ih]

private theorem dot_unit_off (ns : Names) (w : Nat) (bits : List Bool) (off : w ∉ ns) :
    dot (unit ns w).coeffs bits = false := by
  induction ns generalizing bits with
  | nil => rfl
  | cons v ns ih =>
    cases bits with
    | nil => rfl
    | cons b bs =>
      have ne : v ≠ w := fun eq => off (eq ▸ List.mem_cons_self)
      have rest : w ∉ ns := fun used => off (List.mem_cons_of_mem _ used)
      change (v == w) * b + dot (unit ns w).coeffs bs = false
      rw [beq_eq_false_iff_ne.mpr ne,ih bs rest]
      cases b <;> rfl

private theorem dot_unit_at {ns : Names} (unique : ns.Nodup) {w i : Nat} (where_ : ns[i]? = some w)
    (bits : List Bool) : dot (unit ns w).coeffs bits = bits[i]?.getD false := by
  induction ns generalizing bits i with
  | nil => simp at where_
  | cons v ns ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp unique
    cases bits with
    | nil => rfl
    | cons b bs =>
      cases i with
      | zero =>
        have eq : v = w := Option.some.inj where_
        subst v
        change (w == w) * b + dot (unit ns w).coeffs bs = b
        rw [beq_self_eq_true,dot_unit_off ns w bs off]
        cases b <;> rfl
      | succ i =>
        have next : ns[i]? = some w := where_
        have ne : v ≠ w := fun eq => off (eq.symm ▸ List.mem_of_getElem? next)
        change (v == w) * b + dot (unit ns w).coeffs bs = bs[i]?.getD false
        rw [beq_eq_false_iff_ne.mpr ne,ih unique next bs]
        simp only [show (false : Bool) = 0 from rfl,zero_mul,zero_add]

private theorem free_read (F : Equations) {w i : Nat} (atName : (XORSAT.labels F)[i]? = some w)
    (openBit : (certificate F).1[i]? = some none) {seed : List Bool}
    (size : seed.length = (XORSAT.labels F).length) :
    residual (stamp (certificate F).1 (XORSAT.labels F) w).2 seed = seed[i]?.getD false := by
  have equation := AffineSharedElimination.replay_exact (XORSAT.width_compile F)
    (q := unit (XORSAT.labels F) w) (List.length_map _) size
  change residual (stamp (certificate F).1 (XORSAT.labels F) w).2 seed =
    residual (unit (XORSAT.labels F) w) (AffineSharedElimination.lift (certificate F).1 seed) at equation
  have seek : (AffineSharedElimination.lift (certificate F).1 seed)[i]? = seed[i]? :=
    lift_free (t := (certificate F).1) (size.trans (AffineSharedElimination.tape_length ..).symm) openBit
  rw [equation,AffineSharedElimination.residual,dot_unit_at (XORSAT.nodup_labels F) atName,seek]
  exact add_zero _

theorem support_assign (F : Equations) (live : XORSAT.Satisfiable F) (v : Nat) (d : Assignment) :
    ∃ a : Assignment, F.Holds a ∧
      ∀ w ∈ support (XORSAT.labels F) (stamp (certificate F).1 (XORSAT.labels F) v).2.coeffs,
        a w = d w := by
  let ns := XORSAT.labels F
  let seed := ns.map d
  have ready : (certificate F).2 = true := (SignedAffineStamps.analyze_live F).mpr live
  obtain ⟨a,ha,read⟩ := SignedAffineStamps.seed_model F ready (seed := seed) (List.length_map _)
  refine ⟨a,ha,?_⟩
  intro w hw
  obtain ⟨i,whereW,active⟩ := support_mem.mp hw
  have value := free_read F whereW (replay_free active) (seed := seed) (List.length_map _)
  exact (read w (List.mem_of_getElem? whereW)).symm.trans
    (value.trans (by simp [seed,ns,List.getElem?_map,whereW]))

private theorem sum_none (ns : Names) (w : Nat) (away : w ∉ ns) : ((ns.map (· == w)).sum : Bool) = false := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    have notAt : v ≠ w := fun eq => away (eq ▸ List.mem_cons_self)
    have tail : w ∉ ns := fun used => away (List.mem_cons_of_mem _ used)
    change (v == w) + (ns.map (· == w)).sum = false
    rw [beq_eq_false_iff_ne.mpr notAt,ih tail]
    rfl

theorem sum_single (ns : Names) (unique : ns.Nodup) {w : Nat} (hit : w ∈ ns) :
    ((ns.map (· == w)).sum : Bool) = true := by
  induction ns with
  | nil => contradiction
  | cons v ns ih =>
    obtain ⟨away,nodup⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hit with rfl | later
    · change (w == w) + (ns.map (· == w)).sum = true
      rw [beq_self_eq_true,sum_none ns w away]
      rfl
    · have ne : v ≠ w := fun eq => away (eq.symm ▸ later)
      change (v == w) + (ns.map (· == w)).sum = true
      rw [beq_eq_false_iff_ne.mpr ne,ih nodup later]
      rfl

theorem sum_zero (ns : Names) : ((ns.map fun _ => false).sum : Bool) = false := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    change false + (ns.map fun _ => false).sum = false
    rw [ih]
    rfl

theorem support_tied {F : Equations} (live : XORSAT.Satisfiable F) {B : Names}
    (split : Independent F B) {v w : Nat} (used : v ∈ XORSAT.labels F)
    (linked : w ∈ support (XORSAT.labels F) (stamp (certificate F).1 (XORSAT.labels F) v).2.coeffs) :
    v ∈ B ↔ w ∈ B := by
  let ns := XORSAT.labels F
  let t := (certificate F).1
  let r := (stamp t ns v).2
  let ds := support ns r.coeffs
  let seed0 := ns.map fun _ => false
  let seed1 := (unit ns w).coeffs
  have ready : (certificate F).2 = true := (SignedAffineStamps.analyze_live F).mpr live
  obtain ⟨i,atW,one⟩ := support_mem.mp linked
  obtain ⟨a,ha,readA⟩ := SignedAffineStamps.seed_model F ready (seed := seed0) (List.length_map _)
  obtain ⟨b,hb,readB⟩ := SignedAffineStamps.seed_model F ready (seed := seed1) (List.length_map _)
  have localReads (x : Nat) (seen : x ∈ ds) : a x = false ∧ b x = (x == w) := by
    obtain ⟨j,found,active⟩ := support_mem.mp seen
    have free : t[j]? = some none := replay_free active
    have inNames : x ∈ ns := List.mem_of_getElem? found
    have low := free_read F found free (seed := seed0) (List.length_map _)
    have high := free_read F found free (seed := seed1) (List.length_map _)
    exact ⟨(readA x inNames).symm.trans (low.trans (by simp [seed0])),
      (readB x inNames).symm.trans (high.trans (by simp [seed1,unit,List.getElem?_map,found]))⟩
  have aValue : a v = r.rhs := by
    rw [← readA v used]
    change dot r.coeffs seed0 + r.rhs = r.rhs
    rw [show dot r.coeffs seed0 = false from by
      rw [show dot r.coeffs seed0 = ((ds.map fun _ => false).sum : Bool) from dot_support ns r.coeffs _]
      exact sum_zero ds]
    exact zero_add _
  have bValue : b v = true + r.rhs := by
    rw [← readB v used]
    change dot r.coeffs (unit ns w).coeffs + r.rhs = true + r.rhs
    rw [dot_comm,dot_unit_at (XORSAT.nodup_labels F) atW r.coeffs,one]
    rfl
  let m := merge B a b
  have hf : F.Holds m := independent_merge split a b ha hb
  have rendered := (equation_exact ns (stamp t ns v) m).mpr (SignedAffineStamps.stamp_value F hf used)
  change m v + ((ds.map m).sum : Bool) = r.rhs at rendered
  have uniform : ds.map m = ds.map fun x => if w ∈ B then x == w else false := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨low,high⟩ := localReads x hx
    by_cases eq : x = w
    · subst x
      simp [m,merge,low,high]
    · by_cases h : x ∈ B <;> simp [m,merge,low,high,eq,h]
  have addUp : ((ds.map m).sum : Bool) = (if w ∈ B then true else false) := by
    by_cases h : w ∈ B
    · rw [uniform,ite_eq_left h]
      simpa only [h,ite_true] using sum_single ds
        ((XORSAT.nodup_labels F).sublist (support_sublist ns r.coeffs)) linked
    · simpa only [uniform,h,ite_false] using sum_zero ds
  rw [addUp] at rendered
  by_cases atV : v ∈ B <;> by_cases atW : w ∈ B <;> simp_all [m,merge,Bool.add_eq_xor]

def Localizes (ns B : Names) : Prop := ∀ v ∈ ns, ∀ w ∈ ns, v ∈ B → w ∈ B

theorem detects_all_cuts {F : Equations} (live : XORSAT.Satisfiable F) (B : Names) :
    Independent F B ↔ ∀ e ∈ board F, Localizes e.vars B := by
  constructor
  · intro cut e he v hv w hw before
    rw [board_rows live] at he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    have tied (x : Nat) (seen : x ∈ (equation (XORSAT.labels F)
        (stamp (certificate F).1 (XORSAT.labels F) u)).vars) : u ∈ B ↔ x ∈ B := by
      rcases List.mem_cons.mp seen with rfl | h
      · rfl
      · exact support_tied live cut hu h
    exact (tied w hw).mp ((tied v hv).mpr before)
  · intro edges
    apply (independent_iff_merge live).mpr
    intro a b ha hb
    apply (board_exact F _).mp
    have left := (board_exact F a).mpr ha
    have right := (board_exact F b).mpr hb
    intro e he
    by_cases meets : ∃ v ∈ e.vars, v ∈ B
    · obtain ⟨v,hv,hit⟩ := meets
      unfold AffineEquation.Holds
      rw [List.map_congr_left (g := b) (fun w hw => by simp [merge,edges e he v hv w hw hit])]
      exact right e he
    · unfold AffineEquation.Holds
      rw [List.map_congr_left (g := a) (fun w hw => by
        have away : w ∉ B := fun h => meets ⟨w,hw,h⟩
        simp [merge,away])]
      exact left e he

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout
