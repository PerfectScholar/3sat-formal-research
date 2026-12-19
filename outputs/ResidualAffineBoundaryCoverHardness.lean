import ResidualAffineBoundaryCoverNative
import ResidualAffineCertificateNative
import PvsNPNativeBridge

/-! With unboundedly many phases, exactness is hard even for unions of unit CNFs
whose affine hull is guaranteed to be the whole space. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Hardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCertificate (assumptions assumptions_false assumptions_poly)

set_option maxHeartbeats 1500000

def shift (v : Nat) : Nat := v + 2

def reduce (f : CNF Nat) : Phases :=
  [[(0,false)]] :: [[(1,false)]] :: (f.relabel shift).map assumptions

def ports (f : CNF Nat) : List Nat := 0 :: 1 :: f.vars.map shift

theorem assumptions_exact (r : Clause Nat) (a : Assignment) :
    (assumptions r).eval a = true ↔ r.eval a = false := by
  refine ⟨fun yes => (Clause.eval_eq_false_iff ..).mpr ?_,assumptions_false⟩
  intro l member
  have unit : [(l.1,!l.2)] ∈ assumptions r := List.mem_map_of_mem member
  have on := (CNF.eval_eq_true_iff ..).mp yes _ unit
  simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff] using on

private theorem singleton_eval (a : Assignment) (v : Nat) :
    CNF.eval a [[(v,false)]] = true ↔ a v = false := by
  simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil]

theorem reduce_members (f : CNF Nat) (a : Assignment) :
    Members (reduce f) a ↔ a 0 = false ∨ a 1 = false ∨ f.eval (a ∘ shift) = false := by
  constructor
  · rintro ⟨g,used,on⟩
    rcases List.mem_cons.mp used with rfl | after
    · exact .inl ((singleton_eval ..).mp on)
    rcases List.mem_cons.mp after with rfl | tail
    · exact .inr (.inl ((singleton_eval ..).mp on))
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp tail
    have missing := (assumptions_exact r a).mp on
    right; right
    apply Bool.eq_false_iff.mpr
    intro model
    have same : (f.relabel shift).eval a = true := by simpa only [CNF.eval_relabel] using model
    have yes := (CNF.eval_eq_true_iff ..).mp same r hr
    exact Bool.noConfusion (yes.symm.trans missing)
  · rintro (low | low | no)
    · exact ⟨[[(0,false)]],List.mem_cons_self,(singleton_eval ..).mpr low⟩
    · exact ⟨[[(1,false)]],List.mem_cons_of_mem _ List.mem_cons_self,(singleton_eval ..).mpr low⟩
    · have off : (f.relabel shift).eval a = false := by simpa only [CNF.eval_relabel] using no
      obtain ⟨r,hr,reject⟩ := List.all_eq_false.mp off
      exact ⟨assumptions r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hr)),
        assumptions_false (Bool.eq_false_iff.mpr reject)⟩

theorem reduce_units (f : CNF Nat) : ∀ g ∈ reduce f, ∀ r ∈ g, r.length = 1 := by
  intro g used r member
  rcases List.mem_cons.mp used with rfl | after
  · obtain rfl := List.mem_singleton.mp member
    rfl
  rcases List.mem_cons.mp after with rfl | tail
  · obtain rfl := List.mem_singleton.mp member
    rfl
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp tail
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp member
  rfl

theorem reduce_scoped (f : CNF Nat) : ScopedBinary (ports f) (reduce f) := by
  intro g used
  refine ⟨?_,fun r mem => (reduce_units f g used r mem).le.trans (by decide)⟩
  intro v live
  obtain ⟨r,member,b,lit⟩ := CNF.mem_vars.mp live
  rcases List.mem_cons.mp used with rfl | after
  · obtain rfl := List.mem_singleton.mp member
    have name : v = 0 := congrArg Prod.fst (List.mem_singleton.mp lit)
    simp [ports,name]
  rcases List.mem_cons.mp after with rfl | tail
  · obtain rfl := List.mem_singleton.mp member
    have name : v = 1 := congrArg Prod.fst (List.mem_singleton.mp lit)
    simp [ports,name]
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp tail
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp member
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  have name : v = shift k.1 := congrArg Prod.fst (List.mem_singleton.mp lit)
  have label : k.1 ∈ f.vars := CNF.mem_vars.mpr ⟨d,hd,k.2,hk⟩
  rw [name]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := shift) label))

private def overwrite (a : Assignment) (b c : Bool) : Assignment :=
  fun v => if v = 0 then b else if v = 1 then c else a v

theorem triple_holds {H : Equations} {x y z : Assignment}
    (hx : H.Holds x) (hy : H.Holds y) (hz : H.Holds z) :
    H.Holds (fun v => (x v + y v) + z v) := by
  intro e he
  change (((e.vars.map fun v => (x v + y v) + z v).sum : Bool)) = e.rhs
  rw [List.sum_map_add,List.sum_map_add,hx e he,hy e he,hz e he]
  cases e.rhs <;> rfl

private theorem all_from_halves {H : Equations}
    (half₀ : ∀ a : Assignment, a 0 = false → H.Holds a)
    (half₁ : ∀ a : Assignment, a 1 = false → H.Holds a) : ∀ a, H.Holds a := by
  intro a
  let x := overwrite a false (a 1)
  let y := overwrite a (a 0) false
  let z := overwrite a false false
  have hx : H.Holds x := half₀ x rfl
  have hy : H.Holds y := half₁ y rfl
  have hz : H.Holds z := half₀ z rfl
  have combine : (fun v => (x v + y v) + z v) = a := by
    funext v
    by_cases first : v = 0
    · subst v
      cases h : a 0 <;> simp [x,y,z,overwrite,h,Bool.add_eq_xor]
    by_cases second : v = 1
    · subst v
      cases h : a 1 <;> simp [x,y,z,overwrite,h,Bool.add_eq_xor]
    · cases h : a v <;> simp [x,y,z,overwrite,first,second,h,Bool.add_eq_xor]
  exact combine ▸ triple_holds hx hy hz

theorem reduce_full_hull (f : CNF Nat) (a : Assignment) :
    (envelope (ports f) (reduce f)).Holds a := by
  exact all_from_halves
    (fun w low => envelope_contains (reduce_scoped f) ((reduce_members f w).mpr (.inl low)))
    (fun w low => envelope_contains (reduce_scoped f) ((reduce_members f w).mpr (.inr (.inl low)))) a

theorem reduce_cover_iff (f : CNF Nat) : (∀ a, Members (reduce f) a) ↔ ¬ f.Satisfiable := by
  constructor
  · rintro cover ⟨b,model⟩
    let a : Assignment := fun v => if v < 2 then true else b (v-2)
    have same : a ∘ shift = b := by
      funext v
      simp [a,shift]
    have member := (reduce_members f a).mp (cover a)
    simp [show a 0 = true from rfl,show a 1 = true from rfl,same,model] at member
  · intro unsat a
    apply (reduce_members f a).mpr
    exact .inr (.inr (Bool.eq_false_iff.mpr (fun model => unsat ⟨a ∘ shift,model⟩)))

theorem reduce_exactness_iff (f : CNF Nat) : (∃ H, Represents (ports f) (reduce f) H) ↔ ¬ f.Satisfiable := by
  rw [← affine_exactness (reduce_scoped f),fills_exact,← reduce_cover_iff]
  exact ⟨fun fill a => fill a (reduce_full_hull f a),fun cover a _ => cover a⟩

private abbrev C := encCNF
private abbrev N := encNat
private abbrev V := encList N
private abbrev encPhases := encList C

private theorem shift_poly : ComputableInPolyTime shift N N :=
  binary_add' (id' (encIn := N)) (const 2)

theorem reduce_poly : ComputableInPolyTime reduce C encPhases := by
  let body := (map assumptions_poly).comp (CNF.computableInPolyTime_relabel shift_poly)
  exact cons' (const ([[(0,false)]] : CNF Nat)) (cons' (const ([[(1,false)]] : CNF Nat)) body)

theorem ports_poly : ComputableInPolyTime ports C V := by
  let body := (map shift_poly).comp (CNF.computableInPolyTime_vars N)
  exact cons' (const 0) (cons' (const 1) body)

theorem P_eq_NP_of_exactness_decider (ask : List Nat × Phases → Bool)
    (poly : ComputableInPolyTime ask (encPair V encPhases) encBool)
    (correct : ∀ f, ask (ports f,reduce f) = true ↔ ∃ H, Represents (ports f) (reduce f) H)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let answer (f : CNF Nat) := (f.all fun r => Decidable.decide (r.length ≤ 3)) && !ask (ports f,reduce f)
  have time : ComputableInPolyTime answer C encBool := bool_and' (computableInPolyTime_all_length_le 3)
    (bool_not.comp (poly.comp (ports_poly.prod reduce_poly)))
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider answer time (enc := enc)
  intro f
  change answer f = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  classical
  have bit : (!ask (ports f,reduce f)) = true ↔ ¬ ask (ports f,reduce f) = true := by
    cases ask (ports f,reduce f) <;> simp
  simp only [answer,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bit,correct,reduce_exactness_iff,not_not]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Hardness
