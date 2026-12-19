import ResidualSplitPathBinaryAutarkyCoverage

/-! A pair known to be internal excludes every third name in its incident clauses. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed)

abbrev Pair := Nat × Nat
abbrev Entry := Pair × Names
abbrev Index := List Entry

def pairsOn (vs : Names) : List Pair :=
  vs.flatMap fun u => (vs.filter fun v => decide (u < v)).map (u,·)

def rowEntries (r : Clause Nat) : Index :=
  let names := r.map Prod.fst
  (pairsOn names).map (·,names)

def index (f : CNF Nat) : Index := f.flatMap rowEntries

def pairs (t : Index) : List Pair := (t.map Prod.fst).dedup

def containsThird (t : Index) (p : Pair) (v : Nat) : Bool :=
  (v != p.1 && v != p.2) && t.any (fun e => e.1 == p && e.2.contains v)

def mask (vs : Names) (t : Index) (p : Pair) : Names :=
  vs.filter fun v => !containsThird t p v

def seedComponent (f : CNF Nat) (t : Index) (p : Pair) : Names :=
  atSeed (f,mask f.distinctVars t p) p.1

def regions (f : CNF Nat) : List Names :=
  let t := index f
  ((pairs t).map (seedComponent f t)).dedup

def selected (f : CNF Nat) : List Names := (regions f).filter (passes f)

def erasedNames (f : CNF Nat) : Names := (selected f).flatten

def erase (f : CNF Nat) : CNF Nat := outsideRows f (erasedNames f)

theorem mem_pairsOn {vs : Names} {u v : Nat} :
    (u,v) ∈ pairsOn vs ↔ u ∈ vs ∧ v ∈ vs ∧ u < v := by
  simp [pairsOn,List.mem_flatMap,List.mem_map,and_assoc]

theorem index_exact {f : CNF Nat} {u v : Nat} {vs : Names} :
    ((u,v),vs) ∈ index f ↔
      ∃ r ∈ f, r.map Prod.fst = vs ∧ u ∈ vs ∧ v ∈ vs ∧ u < v := by
  constructor
  · intro h
    obtain ⟨r,hr,inRow⟩ := List.mem_flatMap.mp h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp inRow
    obtain ⟨rfl,eqNames⟩ := Prod.mk.inj eq
    exact ⟨r,hr,eqNames,eqNames ▸ mem_pairsOn.mp hp⟩
  · rintro ⟨r,hr,rfl,hu,hv,h⟩
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem (mem_pairsOn.mpr ⟨hu,hv,h⟩)⟩

theorem third_exact {f : CNF Nat} {u v w : Nat} :
    containsThird (index f) (u,v) w = true ↔ w ≠ u ∧ w ≠ v ∧ u < v ∧
      ∃ r ∈ f, u ∈ r.map Prod.fst ∧ v ∈ r.map Prod.fst ∧ w ∈ r.map Prod.fst := by
  unfold containsThird
  simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,beq_iff_eq,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨left,right⟩,⟨⟨p,ns⟩,used,equal,hit⟩⟩
    change p = (u,v) at equal
    subst p
    obtain ⟨r,hr,rfl,a,b,h⟩ := index_exact.mp used
    exact ⟨left,right,h,r,hr,a,b,hit⟩
  · rintro ⟨left,right,order,r,hr,a,b,c⟩
    exact ⟨⟨left,right⟩,⟨((u,v),r.map Prod.fst),index_exact.mpr ⟨r,hr,rfl,a,b,order⟩,rfl,c⟩⟩

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ erasedNames f, b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ h => internal_free (passes_iff.mp (List.mem_filter.mp h).2).2) a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

theorem erase_sublist (f : CNF Nat) : (erase f).Sublist f := List.filter_sublist

def attempt (f : CNF Nat) : Option Bool :=
  (BinaryAutarky.attempt f).elim (BinaryAutarky.attempt (erase f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (hit : BinaryAutarky.attempt f = some b) :
    attempt f = some b := by simp [attempt,hit]

theorem attempt_sound {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases old : BinaryAutarky.attempt f with
  | some _ => exact BinaryAutarky.attempt_sound (by simpa [attempt,old] using hit)
  | none =>
    have next : BinaryAutarky.attempt (erase f) = some b := by simpa [attempt,old] using hit
    exact (BinaryAutarky.attempt_sound next).trans (erase_sat f)

theorem attempt_of_erased_reject {f : CNF Nat}
    (h : BinaryAutarky.attempt (erase f) = some false) : attempt f = some false := by
  cases old : BinaryAutarky.attempt f with
  | none => simpa [attempt,old] using h
  | some b =>
    cases b with
    | false => exact attempt_extends old
    | true =>
      have sat := (erase_sat f).mpr ((BinaryAutarky.attempt_sound old).mp rfl)
      exact Bool.noConfusion ((BinaryAutarky.attempt_sound h).mpr sat)

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary
