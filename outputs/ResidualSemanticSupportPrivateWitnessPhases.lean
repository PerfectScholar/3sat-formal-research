import ResidualSemanticSupportPrivateWitnessRelation

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local)
open PairProjectionSupport (masks masks_capture masks_count)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500

def exteriorTrue (inside word : Names) (r : Clause Nat) : Bool :=
  r.any (fun l => !inside.contains l.1 && (word.contains l.1 == l.2))

def slice (inside word : Names) (body : CNF Nat) : CNF Nat :=
  ((body.filter (fun r => !exteriorTrue inside word r)).map
    (fun r => r.filter (fun l => inside.contains l.1))).dedup

def patch (inside word : Names) (w : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ inside then w v else word.contains v

private theorem exterior_true_iff {inside word : Names} {r : Clause Nat} :
    exteriorTrue inside word r = true ↔ ∃ l ∈ r,l.1 ∉ inside ∧ word.contains l.1 = l.2 := by
  simp [exteriorTrue,List.any_eq_true]

theorem slice_exact (inside word : Names) (body : CNF Nat) (w : Nat → Bool) :
    (slice inside word body).eval w = true ↔ body.eval (patch inside word w) = true := by
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases ext : exteriorTrue inside word r with
    | true =>
      obtain ⟨l,hl,off,value⟩ := exterior_true_iff.mp ext
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa only [patch,ite_eq_right off] using value⟩
    | false =>
      have listed : r.filter (fun l => inside.contains l.1) ∈ slice inside word body :=
        List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,by simp [ext]⟩))
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ listed)
      obtain ⟨seen,insideLit⟩ := List.mem_filter.mp hl
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,by simpa [patch,List.contains_iff_mem.mp insideLit] using value⟩
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row used
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨hr,no⟩ := List.mem_filter.mp listed
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    have insideLit : l.1 ∈ inside := by
      by_contra off
      have ext := exterior_true_iff.mpr ⟨l,hl,off,by simpa [patch,off] using value⟩
      simp [ext] at no
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr insideLit⟩,
      by simpa [patch,insideLit] using value⟩

theorem slice_scope (inside word : Names) (body : CNF Nat) :
    (slice inside word body).distinctVars ⊆ inside := by
  intro v seen
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp seen)
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  exact List.contains_iff_mem.mp (List.mem_filter.mp hl).2

def pick (k : Nat) (g : CNF Nat) : Option Names :=
  (masks k g.distinctVars).find? (fun a => g.eval a.contains)

theorem pick_sound {k : Nat} {g : CNF Nat} {w : Names} (found : pick k g = some w) :
    g.eval w.contains = true :=
  List.find?_some (p := fun (a : Names) => g.eval a.contains) found

theorem pick_complete {k : Nat} {g : CNF Nat} (fit : g.distinctVars.length ≤ k) :
    (pick k g).isSome = true ↔ g.Satisfiable := by
  constructor
  · intro hit
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hit
    exact ⟨w.contains,pick_sound hw⟩
  · rintro ⟨a,model⟩
    let word := g.distinctVars.filter a
    have listed : word ∈ masks k g.distinctVars := masks_capture k _ a fit
    have right : g.eval word.contains = true := by
      have same : g.eval word.contains = g.eval a := by
        apply CNF.eval_congr
        intro v on
        have known : v ∈ g.distinctVars := CNF.mem_distinctVars.mpr on
        apply Bool.eq_iff_iff.mpr
        simp [word,known]
      exact same.trans model
    cases ans : pick k g with
    | none =>
      change (masks k g.distinctVars).find? (fun a => g.eval a.contains) = none at ans
      have failed := List.find?_eq_none.mp ans word listed
      simp [right] at failed
    | some w => rfl

abbrev Key := CNF Nat
abbrev Cache := List (Key × Option Names)
abbrev TableInput := CNF Nat × Region
abbrev Profile := TableInput × Cache

def keys (req : TableInput) : List Key :=
  ((masks 3 req.2.1).map (fun word => slice req.2.2 word req.1)).dedup

def fill (k : Nat) (req : TableInput) : Cache := (keys req).map (fun f => (f,pick k f))

def lookup (cache : Cache) (key : Key) : Option Names :=
  (cache.find? (fun row => row.1 == key)).bind Prod.snd

theorem lookup_fill {key : Key} {req : TableInput} (used : key ∈ keys req) (k : Nat) :
    lookup (fill k req) key = pick k key := by
  unfold lookup
  cases got : (fill k req).find? (fun row => row.1 == key) with
  | none =>
    have entry : (key,pick k key) ∈ fill k req := List.mem_map_of_mem used
    have no := List.find?_eq_none.mp got (key,pick k key) entry
    simp at no
  | some row =>
    have same : row.1 = key := beq_iff_eq.mp (List.find?_some (p := fun (r : Key × Option Names) => r.1 == key) got)
    obtain ⟨actual,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some got)
    exact congrArg (pick k) same

theorem phase_calls_le (k : Nat) (req : TableInput) :
    (fill k req).length ≤ 2^(min 3 req.2.1.length) := by
  rw [fill,List.length_map,← masks_count]
  exact (List.dedup_sublist _).length_le.trans_eq (List.length_map _)

def inspect (k : Nat) (req : TableInput) : Profile := (req,fill k req)

def outcomes (q : Profile) (word : Names) : Option Names :=
  lookup q.2 (slice q.1.2.2 word q.1.1)

def block (border word : Names) : Clause Nat := border.map (fun v => (v,!word.contains v))

def summary (q : Profile) : CNF Nat :=
  ((masks 3 q.1.2.1).filter (fun word => !(outcomes q word).isSome)).map (block q.1.2.1)

theorem blocker_rejects (border word : Names) (a : Nat → Bool) :
    (block border word).eval a = false ↔ ∀ v ∈ border,a v = word.contains v := by
  constructor
  · intro no v hv
    by_contra wrong
    have opposite := Bool.eq_not_of_ne wrong
    have picked : (v,!word.contains v) ∈ block border word := List.mem_map_of_mem hv
    have yes := (Clause.eval_eq_true_iff ..).mpr ⟨(v,!word.contains v),picked,opposite⟩
    simp [yes] at no
  · intro same
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    have eq := (same v hv).symm.trans hit
    change word.contains v = !word.contains v at eq
    cases word.contains v <;> simp at eq

private theorem key_mem {req : TableInput} {word : Names} (used : word ∈ masks 3 req.2.1) :
    slice req.2.2 word req.1 ∈ keys req := List.mem_dedup.mpr (List.mem_map_of_mem used)

theorem outcomes_exact {k : Nat} {req : TableInput} {word : Names} (used : word ∈ masks 3 req.2.1)
    (cap : req.2.2.length ≤ k) :
    (outcomes (inspect k req) word).isSome = true ↔ (slice req.2.2 word req.1).Satisfiable := by
  change (lookup (fill k req) (slice req.2.2 word req.1)).isSome = true ↔ _
  rw [lookup_fill (key_mem used)]
  exact pick_complete (((CNF.nodup_distinctVars _).length_le_of_subset (slice_scope ..)).trans cap)

theorem summary_exact {k : Nat} {f : CNF Nat} {q : Region}
    (borderSmall : q.1.length ≤ 3) (ok : layout k f q.1 q.2 = true) (a : Nat → Bool) :
    (summary (inspect k (localRows f q.2,q))).eval a = true ↔
      ∃ w : Nat → Bool,(∀ v ∉ q.2,w v = a v) ∧ (localRows f q.2).eval w = true := by
  let req : TableInput := (localRows f q.2,q)
  let p := inspect k req
  have layoutOK := layout_exact.mp ok
  let actual := q.1.filter a
  have listed : actual ∈ masks 3 q.1 := masks_capture 3 q.1 a borderSmall
  have agrees (v : Nat) (hv : v ∈ q.1) : a v = actual.contains v := by
    apply Bool.eq_iff_iff.mpr
    simp [actual,hv]
  constructor
  · intro model
    have yes : (outcomes p actual).isSome = true := by
      by_contra bad
      have deny : block q.1 actual ∈ summary p :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,by simp [bad]⟩)
      have fact := (CNF.eval_eq_true_iff ..).mp model _ deny
      rw [(blocker_rejects _ _ _).mpr agrees] at fact
      contradiction
    obtain ⟨w,localModel⟩ := (outcomes_exact listed layoutOK.2.1).mp yes
    let b (v : Nat) := if v ∈ q.2 then w v else a v
    refine ⟨b,fun v hv => by simp [b,hv],?_⟩
    have source := (slice_exact _ _ _ _).mp localModel
    have same : (localRows f q.2).eval b = (localRows f q.2).eval (patch q.2 actual w) := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨r,hr,s,seen⟩ := CNF.mem_vars.mp hv
      rcases layoutOK.2.2.2 r hr (v,s) seen with on | exterior
      · simp [b,patch,on]
      · have away : v ∉ q.2 := fun on => layoutOK.2.2.1 v on exterior
        simpa [b,patch,away] using agrees v exterior
    exact same.trans source
  · rintro ⟨w,agree,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    obtain ⟨word,used,rfl⟩ := List.mem_map.mp hr
    cases h : (block q.1 word).eval a with
    | true => exact h
    | false =>
      have eq := (blocker_rejects _ _ _).mp h
      have fit : (slice q.2 word (localRows f q.2)).Satisfiable := by
        refine ⟨w,(slice_exact _ _ _ _).mpr ?_⟩
        have same : (localRows f q.2).eval (patch q.2 word w) = (localRows f q.2).eval w := by
          apply CNF.eval_congr
          intro v hv
          obtain ⟨r,hr,s,seen⟩ := CNF.mem_vars.mp hv
          by_cases on : v ∈ q.2
          · simp [patch,on]
          · have boundary := (layoutOK.2.2.2 r hr (v,s) seen).resolve_left on
            simpa only [patch,ite_eq_right on] using (eq v boundary).symm.trans (agree v on).symm
        exact same.trans model
      have yes : (outcomes p word).isSome = true :=
        (outcomes_exact (List.mem_filter.mp used).1 layoutOK.2.1).mpr fit
      have no := (List.mem_filter.mp used).2
      change (!(outcomes p word).isSome) = true at no
      simp [yes] at no

def paste (inside privateWord outsideWord : Names) : Names :=
  privateWord.filter (fun v => inside.contains v) ++ outsideWord.filter (fun v => !inside.contains v)

def lift (q : Profile) (outside : Names) : Option Names :=
  let word := q.1.2.1.filter outside.contains
  (outcomes q word).map (fun privateWord => paste q.1.2.2 privateWord outside)

theorem paste_on (inside w a : Names) (v : Nat) :
    (paste inside w a).contains v = if v ∈ inside then w.contains v else a.contains v := by
  apply Bool.eq_iff_iff.mpr
  by_cases on : v ∈ inside <;> simp [paste,on]

theorem lift_exact {k : Nat} {f : CNF Nat} {q : Region} (borderSmall : q.1.length ≤ 3)
    (ok : layout k f q.1 q.2 = true) {a w : Names}
    (done : lift (inspect k (localRows f q.2,q)) a = some w) :
    (localRows f q.2).eval w.contains = true ∧ ∀ v ∉ q.2,w.contains v = a.contains v := by
  let req : TableInput := (localRows f q.2,q)
  let word := q.1.filter a.contains
  let profile := inspect k req
  have listed : word ∈ masks 3 q.1 := masks_capture 3 _ _ borderSmall
  have status : outcomes profile word = pick k (slice q.2 word (localRows f q.2)) :=
    lookup_fill (key_mem (req := req) listed) k
  change (outcomes profile word).map (fun m => paste q.2 m a) = some w at done
  obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp done
  rw [status] at hm
  refine ⟨?_,fun v off => by rw [paste_on,ite_eq_right off]⟩
  have localModel := (slice_exact ..).mp (pick_sound hm)
  have agree : (localRows f q.2).eval (paste q.2 m a).contains =
      (localRows f q.2).eval (patch q.2 word m.contains) := by
    apply CNF.eval_congr
    intro v hv
    rw [paste_on,patch]
    by_cases on : v ∈ q.2
    · simp [on]
    · obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp hv
      have atPort := ((layout_exact.mp ok).2.2.2 r hr (v,b) seen).resolve_left on
      simp [on,word,atPort]
  exact agree.trans localModel

theorem lift_accepts {k : Nat} {f : CNF Nat} {q : Region} (borderSmall : q.1.length ≤ 3)
    (ok : layout k f q.1 q.2 = true) (outside : Names) :
    (lift (inspect k (localRows f q.2,q)) outside).isSome = true ↔
      (summary (inspect k (localRows f q.2,q))).eval outside.contains = true := by
  constructor
  · intro hit
    obtain ⟨w,found⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨localModel,agree⟩ := lift_exact borderSmall ok found
    exact (summary_exact borderSmall ok _).mpr ⟨w.contains,agree,localModel⟩
  · intro hit
    let req : TableInput := (localRows f q.2,q)
    let word := q.1.filter outside.contains
    have listed : word ∈ masks 3 q.1 := masks_capture 3 _ _ borderSmall
    have yes : (outcomes (inspect k req) word).isSome = true := by
      by_contra bad
      have deny : block q.1 word ∈ summary (inspect k req) :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,by simp [bad]⟩)
      have got := (CNF.eval_eq_true_iff ..).mp hit _ deny
      have fail := (blocker_rejects q.1 word outside.contains).mpr (fun v hv => by
        apply Bool.eq_iff_iff.mpr
        simp [word,hv])
      simp [fail] at got
    change ((outcomes (inspect k req) word).map _).isSome = true
    simpa only [Option.isSome_map] using yes

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases
