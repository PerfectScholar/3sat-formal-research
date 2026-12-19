import ResidualAutarkyConsensus

namespace CanonicalResidual.SeedAutarky.Consensus

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope.GuardImplicationTable (Rows vertices vertices_mem read recordRows read_records)

set_option maxHeartbeats 790000

def table (f : CNF Nat) : Rows := snapshot (vertices f) (close (setup f))

def result (f : CNF Nat) (p : Lit) : Marks := read (table f) p

def accepted (f : CNF Nat) (t : Rows) : List Marks := (t.map Prod.snd).filter (passes f)

def domain (f : CNF Nat) : List Nat := (accepted f (table f)).flatMap markNames

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (domain f) f

theorem result_exact {f : CNF Nat} {p q : Lit} (pLive : p ∈ vertices f) :
    q ∈ result f p ↔ q ∈ vertices f ∧ (p,q) ∈ close (setup f) :=
  read_exact pLive

theorem result_id {f : CNF Nat} {p : Lit} (pLive : p ∈ vertices f) : p ∈ result f p :=
  read_identity (g := setup f) pLive _

theorem result_admits {f : CNF Nat} {p : Lit} (pLive : p ∈ vertices f)
    {d : Finset Nat} {a : Nat → Bool} (safe : Autarky f d a) (on : Holds d a p) :
    Admits (result f p) d a :=
  fun _ h => close_sound f _ ((result_exact pLive).mp h).2 d a safe on

theorem result_clash {f : CNF Nat} {p : Lit} (pLive : p ∈ vertices f)
    (contradiction : clash (result f p) = true) {d : Finset Nat} {a : Nat → Bool}
    (safe : Autarky f d a) : ¬ Holds d a p := by
  intro h
  obtain ⟨l,lIn,opposite⟩ := clash_exact.mp contradiction
  have admits := result_admits pLive safe h
  have same := (admits l lIn).2
  have rev := (admits l.negate opposite).2
  rcases l with ⟨v,b⟩
  cases b <;> simp_all [Std.Sat.Literal.negate]

private theorem result_of_row {f : CNF Nat} {p q : Lit} (live : p ∈ vertices f) {r : Clause Nat}
    (rIn : r ∈ f) (qLive : q ∈ vertices f) (checks : accepts (table f) (result f p) q r = true) :
    q ∈ result f p := by
  refine (result_exact live).mpr ⟨qLive,?_⟩
  rw [← close_fixed (setup f)]
  apply grow_mem.mpr
  refine ⟨⟨live,qLive⟩,?_⟩
  have found : f.any (accepts (table f) (result f p) q) = true := List.any_eq_true.mpr ⟨r,rIn,checks⟩
  change ((result f p).contains q || (result f p).any (fun w => (result f w).contains q) ||
    f.any (accepts (table f) (result f p) q)) = true
  simp [found]

theorem old_trace_subset {f : CNF Nat} {p : Lit} (live : p ∈ vertices f) :
    trace f p ⊆ result f p := by
  have contained (n : Nat) : ((SeedAutarky.grow f)^[n] (start f p)) ⊆ result f p := by
    induction n with
    | zero =>
      intro q h
      obtain ⟨_,rfl⟩ := start_mem.mp h
      exact result_id live
    | succ n ih =>
      intro q h
      rw [Function.iterate_succ_apply'] at h
      obtain ⟨qLive,old | ⟨r,rIn,picked⟩⟩ := SeedAutarky.grow_mem.mp h
      · exact ih old
      · obtain ⟨_,touch,alternatives⟩ := picks_exact.mp picked
        obtain ⟨w,hw,on⟩ := trigger_exact.mp touch
        apply result_of_row live rIn qLive
        unfold accepts
        simp only [Bool.and_eq_true]
        refine ⟨trigger_exact.mpr ⟨w,hw,ih on⟩,List.all_eq_true.mpr ?_⟩
        intro l hl
        rcases alternatives l hl with eq | eliminates
        · subst l
          change ((result f p).contains q.negate || clash (result f q) ||
            (result f q).contains q) = true
          have qFound := result_id qLive
          simp [qFound]
        · have no := ih eliminates
          simp [no]
  exact contained _

private theorem recover_mark {s : Marks} {q : Lit}
    (chosen : Holds (markNames s).toFinset (markValue s) q) : q ∈ s := by
  rcases q with ⟨v,b⟩
  cases b
  · obtain ⟨l,hl,name⟩ := List.mem_map.mp (List.mem_toFinset.mp chosen.1)
    rcases l with ⟨x,b⟩
    change x = v at name
    subst x
    cases b
    · exact hl
    · have value : markValue s v = true := List.contains_iff_mem.mpr hl
      have conflict : markValue s v = false := chosen.2
      rw [value] at conflict
      contradiction
  · exact List.contains_iff_mem.mp chosen.2

theorem old_certificate_same {f : CNF Nat} {p : Lit} (live : p ∈ vertices f)
    (ok : clash (trace f p) = false) (done : settled f (trace f p) = true) :
    ∀ q, q ∈ result f p ↔ q ∈ trace f p := by
  obtain ⟨old,uses,sign,_⟩ := settled_least ((vertices_mem ..).mp live) ok done
  have forced := result_admits live old ⟨uses,sign⟩
  exact fun q => ⟨fun h => recover_mark (forced q h),fun h => old_trace_subset live h⟩

theorem domain_exact {f : CNF Nat} {v : Nat} :
    v ∈ domain f ↔ ∃ p ∈ vertices f, v ∈ markNames (result f p) ∧
      clash (result f p) = false ∧ settled f (result f p) = true := by
  have rows : ∀ s, s ∈ (table f).map Prod.snd ↔ ∃ p ∈ vertices f,result f p = s := by
    intro s
    simp only [table,snapshot,recordRows,List.map_map,Function.comp_def,List.mem_map]
    apply exists_congr
    intro p
    apply and_congr_right
    intro live
    simp [result,table,snapshot,read_records,live]
  simp only [domain,accepted,List.mem_flatMap,List.mem_filter,rows,passes,
    Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨_,⟨⟨p,live,rfl⟩,no,done⟩,name⟩
    exact ⟨p,live,name,no,done⟩
  · rintro ⟨p,live,name,no,done⟩
    refine Exists.intro (result f p) (And.intro ?_ name)
    exact And.intro (Exists.intro p (And.intro live rfl)) (And.intro no done)

theorem old_domain_subset (f : CNF Nat) : SeedAutarky.domain f ⊆ domain f := by
  intro v h
  obtain ⟨p,live,used,no,done⟩ := SeedAutarky.domain_exact.mp h
  have same := old_certificate_same live no done
  have sameMem (q : Lit) : (result f p).contains q = (trace f p).contains q :=
    Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using same q)
  have consistent : clash (result f p) = false := by
    apply Bool.eq_false_iff.mpr
    intro opposite
    obtain ⟨q,left,right⟩ := clash_exact.mp opposite
    have bad := clash_exact.mpr ⟨q,(same q).mp left,(same q.negate).mp right⟩
    rw [no] at bad
    contradiction
  have settledEq : settled f (result f p) = settled f (trace f p) := by
    have sameTrigger (r : Clause Nat) : trigger (result f p) r = trigger (trace f p) r := by
      simp only [trigger,sameMem]
    have samePays (r : Clause Nat) : pays (result f p) r = pays (trace f p) r := by
      unfold pays
      rw [funext sameMem]
    simp only [settled,sameTrigger,samePays]
  obtain ⟨l,marks,name⟩ := List.mem_map.mp used
  exact domain_exact.mpr ⟨p,live,List.mem_map.mpr ⟨l,(same l).mpr marks,name⟩,
    consistent,settledEq.trans done⟩

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ ∃ b,f.eval b = true ∧ ∀ v ∉ domain f,b v = a v := by
  let ds := (accepted f (table f)).map fun s => (markNames s,markValue s)
  have safe : ∀ d ∈ ds,Autarky f d.1.toFinset d.2 := by
    intro d hit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hit
    have all := (List.mem_filter.mp hs).2
    simp only [passes,Bool.and_eq_true,Bool.not_eq_true'] at all
    exact settled_autarky all.1 all.2
  unfold step
  simpa [ds,domain,List.flatMap_map] using ReciprocalAutarky.erase_family_exact ds safe a

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,h⟩ => let ⟨b,m,_⟩ := (step_exact f a).mp h; ⟨b,m⟩,
    fun ⟨a,h⟩ => ⟨a,(step_exact f a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

end CanonicalResidual.SeedAutarky.Consensus
