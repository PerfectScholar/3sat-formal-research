import ResidualPhaseRelativeBorderNative
import ResidualBinaryBasis

/-! Minimum framed bit length for a relative binary summary over three names. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Minimum

open Cslib.Logic.PL Cslib.Complexity

abbrev Mask := List Phase
abbrev Entry := Mask × Option (CNF Nat)
abbrev Table := List Entry

def masks : List Mask := phases.sublists

theorem mask_count : masks.length = 256 := by rw [masks,List.length_sublists]; rfl

def bits (g : CNF Nat) : Nat := (encCNF g).length

theorem append_bits (f g : CNF Nat) : bits (f ++ g) = bits f + bits g :=
  PrimeBasis.append_bits f g

theorem cons_bits (r : Clause Nat) (g : CNF Nat) : bits (r :: g) = bits [r] + bits g := by
  exact append_bits [r] g

def get (t : Table) (ns : Mask) : Option (CNF Nat) :=
  (t.find? fun entry => entry.1 == ns).bind Prod.snd

private theorem get_map (keys : List Mask) (f : Mask → Option (CNF Nat)) {ns : Mask}
    (used : ns ∈ keys) : get (keys.map fun key => (key,f key)) ns = f ns := by
  induction keys with
  | nil => contradiction
  | cons head tail ih =>
    by_cases eq : head = ns
    · subst head; simp [get]
    · have inside := (List.mem_cons.mp used).resolve_left (Ne.symm eq)
      simpa [get,eq] using ih inside

def better (first second : Option (CNF Nat)) : Option (CNF Nat) :=
  match first, second with
  | none, other => other
  | some g, none => some g
  | some g, some h => if bits g ≤ bits h then some g else some h

private theorem better_from {a b : Option (CNF Nat)} {g : CNF Nat} (hit : better a b = some g) :
    a = some g ∨ b = some g := by
  cases a <;> cases b <;> simp_all [better]
  split at hit <;> simp_all

private theorem better_left {a b : Option (CNF Nat)} {g : CNF Nat} (ha : a = some g) :
    ∃ h, better a b = some h ∧ bits h ≤ bits g := by
  subst a
  cases b with
  | none => exact ⟨g,rfl,le_rfl⟩
  | some h =>
    by_cases costs : bits g ≤ bits h
    · exact ⟨g,by simp [better,costs],le_rfl⟩
    · exact ⟨h,by simp [better,costs],Nat.le_of_lt (Nat.lt_of_not_ge costs)⟩

private theorem better_right {a b : Option (CNF Nat)} {g : CNF Nat} (hb : b = some g) :
    ∃ h, better a b = some h ∧ bits h ≤ bits g := by
  subst b
  cases a with
  | none => exact ⟨g,rfl,le_rfl⟩
  | some h =>
    by_cases costs : bits h ≤ bits g
    · exact ⟨h,by simp [better,costs],costs⟩
    · exact ⟨g,by simp [better,costs],le_rfl⟩

def residual (border : Border) (r : Clause Nat) (ns : Mask) : Mask :=
  ns.filter fun s => evalPhase border s r

def initial : Table := masks.map fun ns => (ns, if ns.isEmpty then some [] else none)

def step (border : Border) (r : Clause Nat) (previous : Table) : Table :=
  masks.map fun ns => (ns, better (get previous ns) ((get previous (residual border r ns)).map (r :: ·)))

def build (border : Border) : Nat → CNF Nat → Table
  | 0, _ => initial
  | _+1, [] => initial
  | n+1, r :: rows => step border r (build border n rows)

theorem build_count (border : Border) (n : Nat) (rows : CNF Nat) :
    (build border n rows).length = 256 := by
  cases n <;> cases rows <;> simp [build,initial,step,mask_count]

def Covers (border : Border) (ns : Mask) (g : CNF Nat) : Prop :=
  ∀ s ∈ ns, evalTable border s g = false

private theorem cover_cons {border : Border} {ns : Mask} {r : Clause Nat} {g : CNF Nat}
    (covers : Covers border (residual border r ns) g) : Covers border ns (r :: g) := by
  intro s hs
  change (evalPhase border s r && evalTable border s g) = false
  cases h : evalPhase border s r
  · rfl
  · have tail := covers s (List.mem_filter.mpr ⟨hs,h⟩)
    simp [tail]

private theorem restrict_cover {border : Border} {ns : Mask} {r : Clause Nat} {g : CNF Nat}
    (covers : Covers border ns g) : Covers border (residual border r ns) (g.filter (· != r)) := by
  intro s hs
  obtain ⟨inMask,accepted⟩ := List.mem_filter.mp hs
  obtain ⟨z,hz,failed⟩ := List.all_eq_false.mp (covers s inMask)
  have diff : z ≠ r := by
    rintro rfl
    rw [accepted] at failed
    contradiction
  exact List.all_eq_false.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp [diff]⟩,failed⟩

private theorem bits_drop_repeats {r : Clause Nat} {g : CNF Nat} (used : r ∈ g) :
    bits (r :: g.filter (· != r)) ≤ bits g := by
  induction g with
  | nil => contradiction
  | cons z zs ih =>
    by_cases eq : z = r
    · subst z
      have kept : (r :: zs).filter (· != r) = zs.filter (· != r) := by simp
      rw [kept,cons_bits r (zs.filter (· != r)),cons_bits r zs]
      exact Nat.add_le_add_left (BinaryBasis.sublist_encoding List.filter_sublist) _
    · have tail := ih ((List.mem_cons.mp used).resolve_left (Ne.symm eq))
      have kept : (z :: zs).filter (· != r) = z :: zs.filter (· != r) := by simp [eq]
      rw [kept,cons_bits r (z :: zs.filter (· != r)),cons_bits z (zs.filter (· != r)),cons_bits z zs]
      rw [cons_bits r (zs.filter (· != r))] at tail
      omega

def Optimal (border : Border) (ns : Mask) (rows : CNF Nat) (result : Option (CNF Nat)) : Prop :=
  (∀ g, result = some g → g ⊆ rows ∧ Covers border ns g) ∧
  ∀ g, g ⊆ rows → Covers border ns g → ∃ out, result = some out ∧ bits out ≤ bits g

private theorem initial_optimal (border : Border) {ns : Mask} (valid : ns.Sublist phases) :
    Optimal border ns [] (get initial ns) := by
  have key : ns ∈ masks := List.mem_sublists.mpr valid
  rw [initial,get_map masks _ key]
  refine ⟨?_,?_⟩
  · intro g hit
    cases ns with
    | nil =>
      have same : [] = g := Option.some.inj hit
      subst g
      exact ⟨List.Subset.refl _,by simp [Covers]⟩
    | cons s ss => contradiction
  · intro g fits covers
    have empty : g = [] := List.subset_nil.mp fits
    subst g
    cases ns with
    | nil => exact ⟨[],rfl,le_rfl⟩
    | cons s ss =>
      have impossible := covers s (by simp)
      contradiction

private theorem step_optimal {border : Border} {r : Clause Nat} {rows : CNF Nat} {previous : Table}
    (ih : ∀ ns, ns.Sublist phases → Optimal border ns rows (get previous ns))
    {ns : Mask} (valid : ns.Sublist phases) : Optimal border ns (r :: rows) (get (step border r previous) ns) := by
  have key : ns ∈ masks := List.mem_sublists.mpr valid
  rw [step,get_map masks _ key]
  have skipped := ih ns valid
  have selected := ih (residual border r ns) (List.filter_sublist.trans valid)
  constructor
  · intro g hit
    rcases better_from hit with old | withRow
    · obtain ⟨fits,covers⟩ := skipped.1 g old
      exact ⟨fun _ h => List.mem_cons_of_mem _ (fits h),covers⟩
    · obtain ⟨tail,htail,same⟩ := Option.map_eq_some_iff.mp withRow
      subst g
      obtain ⟨fits,covers⟩ := selected.1 tail htail
      exact ⟨List.cons_subset_cons r fits,cover_cons covers⟩
  · intro g fits covers
    by_cases used : r ∈ g
    · have tailFits : g.filter (· != r) ⊆ rows := by
        intro x hx
        obtain ⟨present,ne⟩ := List.mem_filter.mp hx
        exact (List.mem_cons.mp (fits present)).resolve_left (by simpa using ne)
      obtain ⟨tail,found,cheap⟩ := selected.2 _ tailFits (restrict_cover covers)
      have right : (get previous (residual border r ns)).map (r :: ·) = some (r :: tail) := by rw [found]; rfl
      obtain ⟨out,hit,betterCost⟩ := better_right (a := get previous ns) right
      have cost : bits (r :: tail) ≤ bits (r :: g.filter (· != r)) := by
        rw [cons_bits r tail,cons_bits r (g.filter (· != r))]
        exact Nat.add_le_add_left cheap _
      exact ⟨out,hit,betterCost.trans (cost.trans (bits_drop_repeats used))⟩
    · have tailFits : g ⊆ rows := fun _ hx =>
        (List.mem_cons.mp (fits hx)).resolve_left (fun e => used (e ▸ hx))
      obtain ⟨out,found,cheap⟩ := skipped.2 _ tailFits covers
      obtain ⟨res,hit,cost⟩ := better_left (b := (get previous (residual border r ns)).map (r :: ·)) found
      exact ⟨res,hit,cost.trans cheap⟩

theorem build_optimal (border : Border) (n : Nat) (rows : CNF Nat) (enough : rows.length ≤ n)
    (ns : Mask) (valid : ns.Sublist phases) : Optimal border ns rows (get (build border n rows) ns) := by
  induction n generalizing rows ns with
  | zero =>
    have eq : rows = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst rows
    exact initial_optimal border valid
  | succ n ih =>
    cases rows with
    | nil => exact initial_optimal border valid
    | cons r rows =>
      exact step_optimal (fun t ht => ih rows (by simpa using enough) t ht) valid

def choose (border : Border) (answers : Answers) : Option (CNF Nat) :=
  if answers.all (fun e => e.2.isSome) then
    get (build border 43 (hull border (yesPhases answers))) (noPhases answers)
  else none

private theorem hull_optimal (border : Border) {ans : Answers} (valid : (noPhases ans).Sublist phases) :
    Optimal border (noPhases ans) (hull border (yesPhases ans))
      (get (build border 43 (hull border (yesPhases ans))) (noPhases ans)) := by
  apply build_optimal border _ _ _ _ valid
  rw [← candidate_count border,hull]
  exact List.length_filter_le ..

theorem choose_sound {border : Border} {ans : Answers} {g : CNF Nat} (valid : (noPhases ans).Sublist phases)
    (hit : choose border ans = some g) : Ready ans ∧ WidthTwo border g ∧ Represents border ans g := by
  unfold choose at hit
  split at hit
  · rename_i ready
    obtain ⟨fits,covers⟩ := (hull_optimal border valid).1 g hit
    refine ⟨List.all_eq_true.mp ready,fun r hr => hull_width _ _ r (fits hr),?_⟩
    intro s b hs
    cases b
    · exact covers s (mem_no.mpr hs)
    · exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp (hull_keeps (mem_yes.mpr hs)) r (fits hr))
  · contradiction

theorem choose_optimal {border : Border} {ans : Answers} (valid : (noPhases ans).Sublist phases)
    (ready : Ready ans) {g : CNF Nat} (width : WidthTwo border g) (rep : Represents border ans g) :
    ∃ out, choose border ans = some out ∧ bits out ≤ bits g := by
  unfold choose
  simp only [List.all_eq_true.mpr ready,ite_true]
  apply (hull_optimal border valid).2 g
  · intro r hr
    exact List.mem_filter.mpr ⟨mem_candidates.mpr (width r hr),
      List.all_eq_true.mpr (fun s hs => List.all_eq_true.mp (rep s true (mem_yes.mp hs)) r hr)⟩
  · intro s hs
    exact rep s false (mem_no.mp hs)

theorem noPhases_sublist (f : CNF Nat) (q : Region) : (noPhases (phaseAnswers f q)).Sublist phases := by
  unfold noPhases phaseAnswers
  rw [List.filter_map,List.map_map]
  change (((phases.filter (live f q)).filter _).map id).Sublist phases
  rw [List.map_id]
  exact List.filter_sublist.trans List.filter_sublist

def minimum (f : CNF Nat) (q : Region) : Option (CNF Nat) := choose q.1 (phaseAnswers f q)

theorem minimum_sound {f : CNF Nat} {q : Region} {g : CNF Nat} (hit : minimum f q = some g) :
    Ready (phaseAnswers f q) ∧ WidthTwo q.1 g ∧ Represents q.1 (phaseAnswers f q) g :=
  choose_sound (noPhases_sublist f q) hit

theorem minimum_optimal {f : CNF Nat} {q : Region} (ready : Ready (phaseAnswers f q)) {g : CNF Nat}
    (width : WidthTwo q.1 g) (rep : Represents q.1 (phaseAnswers f q) g) :
    ∃ out, minimum f q = some out ∧ bits out ≤ bits g :=
  choose_optimal (noPhases_sublist f q) ready width rep

theorem minimum_iff {f : CNF Nat} {q : Region} :
    (minimum f q).isSome = true ↔ (summarize f q).isSome = true := by
  rw [summarize,read_iff]
  constructor
  · intro hit
    obtain ⟨g,h⟩ := Option.isSome_iff_exists.mp hit
    have facts := minimum_sound h
    exact ⟨facts.1,g,facts.2⟩
  · rintro ⟨ready,g,width,rep⟩
    obtain ⟨out,h,_⟩ := minimum_optimal ready width rep
    rw [h]
    rfl

theorem minimum_replacement {f : CNF Nat} {q : Region} {g : CNF Nat}
    (closed : Closed f q) (hit : minimum f q = some g) (a : Nat → Bool) :
    (TwoTerminal.outsideRows f q.2 ++ g : CNF Nat).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ f.eval b = true := by
  obtain ⟨raw,rawHit⟩ := Option.isSome_iff_exists.mp (minimum_iff.mp (by rw [hit]; rfl))
  have facts := minimum_sound hit
  have original := read_sound rawHit
  rw [← summary_replacement closed rawHit a,CNF.eval_append,CNF.eval_append]
  by_cases exterior : (TwoTerminal.outsideRows f q.2).eval a = true
  · have active := (live_iff closed.1).mpr ⟨a,core_model exterior,rfl⟩
    cases h : HullSplit.solve (pin (TwoTerminal.localRows f q.2) q.1 (phaseOf q.1 a)) with
    | none =>
      have impossible := facts.1 _ (mem_phaseAnswers.mpr ⟨active,h⟩)
      contradiction
    | some b =>
      have inTable := mem_phaseAnswers.mpr ⟨active,h⟩
      have eq := (facts.2.2 _ _ inTable).trans (original.2.2 _ _ inTable).symm
      rw [evalTable_eq facts.2.1 a,evalTable_eq original.2.1 a] at eq
      rw [eq]
  · simp [Bool.eq_false_of_not_eq_true exterior]

def cap (f : CNF Nat) (q : Region) (g : CNF Nat) : Option (CNF Nat) :=
  if bits g ≤ bits (TwoTerminal.localRows f q.2) then some (TwoTerminal.outsideRows f q.2 ++ g) else none

def reduce (f : CNF Nat) (q : Region) : Option (CNF Nat) := (minimum f q).bind (cap f q)

theorem reduce_iff {f : CNF Nat} {q : Region} :
    (reduce f q).isSome = true ↔ Ready (phaseAnswers f q) ∧ ∃ g,
      WidthTwo q.1 g ∧ Represents q.1 (phaseAnswers f q) g ∧ bits g ≤ bits (TwoTerminal.localRows f q.2) := by
  constructor
  · unfold reduce
    cases h : minimum f q with
    | none => simp
    | some g =>
      intro hit
      have fits : bits g ≤ bits (TwoTerminal.localRows f q.2) := by
        by_contra no
        simp [cap,no] at hit
      have facts := minimum_sound h
      exact ⟨facts.1,g,facts.2.1,facts.2.2,fits⟩
  · rintro ⟨ready,g,width,rep,fits⟩
    obtain ⟨out,hit,cost⟩ := minimum_optimal ready width rep
    simp [reduce,hit,cap,cost.trans fits]

theorem reduce_exact {f out : CNF Nat} {q : Region} (closed : Closed f q) (hit : reduce f q = some out)
    (a : Nat → Bool) :
    (out.eval a = true ↔ ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ f.eval b = true) ∧ bits out ≤ bits f := by
  obtain ⟨g,found,capped⟩ := Option.bind_eq_some_iff.mp hit
  unfold cap at capped
  split at capped
  · rename_i fits
    obtain rfl := (Option.some.inj capped).symm
    refine ⟨minimum_replacement closed found a,?_⟩
    have partition := List.filter_append_perm (TwoTerminal.touches q.2) f
    have encoded := (partition.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encRow)).length_eq
    change bits (TwoTerminal.localRows f q.2 ++ TwoTerminal.outsideRows f q.2) = bits f at encoded
    rw [← encoded,append_bits (TwoTerminal.outsideRows f q.2) g,
      append_bits (TwoTerminal.localRows f q.2) (TwoTerminal.outsideRows f q.2)]
    omega
  · contradiction

end CanonicalResidual.ProjectionWidth.RelativeBorder.Minimum
