import ResidualAffinePhaseTransferExact
import ResidualAffinePropagationBarrierNative

/-! The exact scope-mask problem can encode the disjoint XOR-triple and
binary-clause decision problem while the input formula has a known model. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness

open Cslib Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open BinaryTorsoPath.TwoCut.ScopedFlips (Word Scope row words_complete row_word row_scope width_exact)

local notation "readScope" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict
local notation "rowScope" => BinaryTorsoPath.TwoCut.ScopedFlips.scopeAt
local notation "scopes" => BinaryTorsoPath.TwoCut.ScopedFlips.scopeList
local notation "table" => BinaryTorsoPath.TwoCut.ScopedFlips.tableAt
local notation "bitAt" => BinaryTorsoPath.TwoCut.ScopedFlips.bit
local notation "moveWord" => BinaryTorsoPath.TwoCut.ScopedFlips.shift
local notation "prepare" => CanonicalResidual.PhaseJoin.AffinePropagationBarrier.prepare
abbrev Fresh := CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Fresh

def leftLit (c : Row) : Literal Nat := c.headD (0,false)
def rightLit (c : Row) : Literal Nat := c.getD 1 (0,false)
def port (c : Row) : Scope := (0,(leftLit c).1,(rightLit c).1)
def targetRow (c : Row) : Row := row (port c) (false,!(leftLit c).2,!(rightLit c).2)

def packet (c : Row) : CNF Nat :=
  [row (port c) (true,false,false),row (port c) (true,false,true),
   row (port c) (true,true,false),targetRow c]

def body (f : CNF Nat) : CNF Nat := f.flatMap packet
def lift (q : Query) : Query := (q.1,body q.2)
def reduce (f : CNF Nat) : Probe := (lift (prepare f),(0,true))

private theorem targetRow_eq {c : Row} (hc : c.length = 2) : targetRow c = (0,true) :: c := by
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp hc
  simp [targetRow,port,leftLit,rightLit,row]

private theorem in_packet {r c : Row} (used : r ∈ packet c) :
    r = row (port c) (true,false,false) ∨ r = row (port c) (true,false,true) ∨
      r = row (port c) (true,true,false) ∨ r = targetRow c := by
  simpa [packet] using used

theorem body_width (f : CNF Nat) : BinaryTorsoPath.TwoCut.ScopedFlips.Width (body f) := by
  intro r used
  obtain ⟨c,_,hr⟩ := List.mem_flatMap.mp used
  rcases in_packet hr with rfl | rfl | rfl | rfl <;> rfl

theorem pad_body (f : CNF Nat) : Orbit.pad (body f) = body f := by
  have same : ∀ r ∈ body f, Orbit.padRow r = id r := by
    intro r used
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (body_width f r used)
    rfl
  simpa only [Orbit.pad,List.map_id_fun,id_eq] using List.map_congr_left same

theorem scopes_body (f : CNF Nat) (s : Scope) : s ∈ scopes (body f) ↔ ∃ c ∈ f, port c = s := by
  constructor
  · intro used
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨c,hc,packetRow⟩ := List.mem_flatMap.mp hr
    refine ⟨c,hc,?_⟩
    rcases in_packet packetRow with rfl | rfl | rfl | rfl <;>
      simpa only [targetRow,row_scope] using eq
  · rintro ⟨c,hc,rfl⟩
    have sample : row (port c) (true,false,false) ∈ body f :=
      List.mem_flatMap.mpr ⟨c,hc,List.mem_cons_self⟩
    apply List.mem_dedup.mpr
    exact List.mem_map.mpr ⟨_,sample,row_scope _ _⟩

theorem high_word (f : CNF Nat) (s : Scope) (used : s ∈ scopes (body f)) (w : Word) (side : w.1 = true) :
    bitAt (table (body f) s) w = false ↔ w = (true,true,true) := by
  obtain ⟨c,hc,rfl⟩ := (scopes_body f s).mp used
  obtain ⟨g,x,y⟩ := w
  change g = true at side
  subst g
  simp only [BinaryTorsoPath.TwoCut.ScopedFlips.tableAt,BinaryTorsoPath.TwoCut.ScopedFlips.bit_tabulate,
    Bool.eq_false_iff]
  have invalid (x y : Bool) (off : ¬ (true,x,y) = (true,true,true)) :
      row (port c) (true,x,y) ∈ body f := by
    apply List.mem_flatMap.mpr
    refine ⟨c,hc,?_⟩
    cases x <;> cases y <;> simp_all [packet]
  have live : row (port c) (true,true,true) ∉ body f := by
    intro found
    obtain ⟨r,_,bc⟩ := List.mem_flatMap.mp found
    rcases in_packet bc with h | h | h | h <;>
      have word := congrArg BinaryTorsoPath.TwoCut.ScopedFlips.wordAt h <;>
      simp [targetRow,row_word] at word
  constructor
  · intro none
    by_contra unequal
    exact none (List.contains_iff_mem.mpr (invalid x y unequal))
  · intro eq present
    exact (eq ▸ live) (List.contains_iff_mem.mp present)

theorem low_eval {f : CNF Nat} (binary : ∀ c ∈ f, c.length = 2) {a : Assignment} (gate : a 0 = false) :
    (body f).eval a = true ↔ f.eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro all c hc
    have use : targetRow c ∈ body f := List.mem_flatMap.mpr ⟨c,hc,by simp [packet]⟩
    simpa [targetRow_eq (binary c hc),Clause.eval_cons,Literal.eval,gate] using all _ use
  · intro model r used
    obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp used
    rcases in_packet hr with rfl | rfl | rfl | rfl
    · simp [row,port,Clause.eval_cons,Literal.eval,gate]
    · simp [row,port,Clause.eval_cons,Literal.eval,gate]
    · simp [row,port,Clause.eval_cons,Literal.eval,gate]
    · simpa [targetRow_eq (binary c hc),Clause.eval_cons,Literal.eval,gate] using model c hc

theorem high_model (f : CNF Nat) : (body f).eval (fun _ => true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨c,_,hr⟩ := List.mem_flatMap.mp used
  rcases in_packet hr with rfl | rfl | rfl | rfl <;>
    simp [row,targetRow,Clause.eval_cons,Literal.eval]

theorem slot_for_port {q : Query} (fresh : Fresh q) (binary : ∀ c ∈ q.2, c.length = 2)
    (s : Scope) (used : s ∈ scopes (body q.2)) : slots s 0 = (true,false,false) := by
  obtain ⟨c,hc,rfl⟩ := (scopes_body q.2 s).mp used
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp (binary c hc)
  have hx := fresh.2 _ hc x List.mem_cons_self
  have hy := fresh.2 _ hc y (by simp)
  simp [slots,port,leftLit,rightLit,hx,hy]

theorem singleton_allowed (t : BinaryTorsoPath.TwoCut.ScopedFlips.Table)
    (only : ∀ w : Word, w.1 = true → (bitAt t w = false ↔ w = (true,true,true))) (d : Word) :
    allowed (t,(true,false,false),true) d = true ↔
      d.1 = true ∧ bitAt t (moveWord (true,true,true) d) = false := by
  constructor
  · intro hit
    have gate := (Bool.and_eq_true_iff.mp hit).1
    exact ⟨by simpa [agrees] using gate,
      allowed_transport hit (by simp [agrees]) ((only _ rfl).mpr rfl)⟩
  · rintro ⟨gate,ok⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp [agrees,gate],List.all_eq_true.mpr ?_⟩
    intro w _
    by_cases side : w.1 = true
    · cases v : bitAt t w with
      | true => simp
      | false => rw [(only w side).mp v]; simp [agrees,ok]
    · simp [agrees,side]

theorem kernel_xor_exact {F : Equations} {a : Assignment} (base : F.Holds a) (b : Assignment) :
    (Orbit.kernel F).Holds (FlipNormalization.xor a b) ↔ F.Holds b := by
  constructor
  · intro shift
    have restored := AffineTriangularPivots.xor_board base (fun e he =>
      shift ⟨e.vars,false⟩ (List.mem_map_of_mem he))
    have same : FlipNormalization.xor a (FlipNormalization.xor a b) = b := by
      funext v
      change (a v ^^ (a v ^^ b v)) = b v
      cases a v <;> cases b v <;> rfl
    rwa [same] at restored
  · intro holds e he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    change ((r.vars.map fun x => a x + b x).sum : Bool) = false
    rw [List.sum_map_add,base r hr,holds r hr]
    cases r.rhs <;> rfl

theorem scope_mask_exact {q : Query} (fresh : Fresh q) (binary : ∀ c ∈ q.2,c.length = 2)
    (d : Assignment) (gate : d 0 = true) :
    (∀ s ∈ scopes (body q.2), allowed (condition (body q.2) (0,true) s) (readScope s d) = true) ↔
      q.2.eval (FlipNormalization.xor (fun _ => true) d) = true := by
  have down : FlipNormalization.xor (fun _ => true) d 0 = false := by simp [FlipNormalization.xor,gate]
  rw [← low_eval binary down,BinaryTorsoPath.TwoCut.ScopedFlips.eval_scopes (body_width q.2)]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  have slots := slot_for_port fresh binary s hs
  have flip : (readScope s d).1 = true := by
    obtain ⟨c,_,rfl⟩ := (scopes_body q.2 s).mp hs
    exact gate
  unfold condition
  rw [slots,singleton_allowed _ (high_word q.2 s hs),and_iff_right flip]
  rfl

private theorem ones_xor_involutive (a : Assignment) :
    FlipNormalization.xor (fun _ => true) (FlipNormalization.xor (fun _ => true) a) = a := by
  funext v
  change (true ^^ (true ^^ a v)) = a v
  cases a v <;> rfl

theorem mask_lift_iff {q : Query} (fresh : Fresh q) (binary : ∀ c ∈ q.2,c.length = 2)
    (ones : q.1.Holds (fun _ => true)) : HasMask (lift q,(0,true)) ↔ Satisfiable q := by
  have shape := body_width q.2
  change (BinaryTorsoPath.TwoCut.ScopedFlips.Width (Orbit.pad (body q.2)) ∧ ∃ d : Assignment,
    d 0 = true ∧ (Orbit.kernel q.1).Holds d ∧
    ∀ s ∈ scopes (Orbit.pad (body q.2)), allowed (condition (Orbit.pad (body q.2)) (0,true) s) (readScope s d) = true) ↔ _
  rw [pad_body,and_iff_right shape]
  constructor
  · rintro ⟨d,gate,board,tableChecks⟩
    refine ⟨FlipNormalization.xor (fun _ => true) d,?_,(scope_mask_exact fresh binary d gate).mp tableChecks⟩
    apply (kernel_xor_exact ones _).mp
    rwa [ones_xor_involutive]
  · rintro ⟨a,ha,eval⟩
    let b := AffinePropagationBarrier.setGuard false a
    let d := FlipNormalization.xor (fun _ => true) b
    have gate : d 0 = true := rfl
    have model : q.1.Holds b := (AffinePropagationBarrier.setGuard_board fresh a false).mpr ha
    have same : FlipNormalization.xor (fun _ => true) d = b := ones_xor_involutive b
    refine ⟨d,gate,(kernel_xor_exact ones b).mpr model,(scope_mask_exact fresh binary d gate).mpr ?_⟩
    rw [same,AffinePropagationBarrier.setGuard_cnf fresh]
    exact eval

theorem prepare_ones (f : CNF Nat) : (prepare f).1.Holds (fun _ => true) := by
  unfold AffinePropagationBarrier.prepare
  split
  · intro e he
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    rfl
  · simp [AffinePropagationBarrier.bad,AffineSystem.Holds]

theorem reduce_exact (f : CNF Nat) : HasMask (reduce f) ↔ f ∈ ThreeSAT :=
  (mask_lift_iff (AffinePropagationBarrier.prepare_fixed f).fresh
    (AffinePropagationBarrier.prepare_fixed f).binary (prepare_ones f)).trans (AffinePropagationBarrier.prepare_exact f)

theorem outputs_satisfiable (f : CNF Nat) : Satisfiable (reduce f).1 :=
  ⟨fun _ => true,prepare_ones f,high_model (prepare f).2⟩

theorem outputs_board (f : CNF Nat) :
    (∀ e ∈ (reduce f).1.1, e.vars.length = 3) ∧
      (reduce f).1.1.Pairwise (fun e d => ∀ v ∈ e.vars, v ∉ d.vars) :=
  ⟨(AffinePropagationBarrier.prepare_fixed f).rows,(AffinePropagationBarrier.prepare_fixed f).disjoint⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness
