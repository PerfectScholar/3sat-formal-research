import ResidualIndependentBinaryPhaseCover

/-! Local recoding compatibility for two-bit blocks. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

open BoundaryStates

abbrev Choice := Bool × Bool
abbrev Mode := Fin 3

def encode (p : Mode) (x : Choice) : Choice :=
  if p.val = 0 then x else if p.val = 1 then (x.1,x.1 ^^ x.2) else (x.2,x.1 ^^ x.2)

def decode (p : Mode) (x : Choice) : Choice :=
  if p.val = 0 then x else if p.val = 1 then (x.1,x.1 ^^ x.2) else (x.1 ^^ x.2,x.1)

def bitMedian (x y z : Choice) : Choice :=
  (majority x.1 y.1 z.1,majority x.2 y.2 z.2)

def median (p : Mode) (x y z : Choice) : Choice :=
  decode p (bitMedian (encode p x) (encode p y) (encode p z))

theorem decode_encode : ∀ (p : Mode) (x : Choice), decode p (encode p x) = x := by decide +kernel

theorem encode_decode : ∀ (p : Mode) (x : Choice), encode p (decode p x) = x := by decide +kernel

theorem median_recoded (p : Mode) (x y z : Choice) :
    encode p (median p x y z) = bitMedian (encode p x) (encode p y) (encode p z) :=
  encode_decode _ _

theorem median_repeat (p : Mode) (x y : Choice) :
    median p x x y = x ∧ median p x y x = x ∧ median p y x x = x := by
  have h₁ : bitMedian (encode p x) (encode p x) (encode p y) = encode p x := by
    simp only [bitMedian,majorityFirstSecond _ _ _ _ rfl rfl,Prod.mk.eta]
  have h₂ : bitMedian (encode p x) (encode p y) (encode p x) = encode p x := by
    simp only [bitMedian,majorityFirstThird _ _ _ _ rfl rfl,Prod.mk.eta]
  have h₃ : bitMedian (encode p y) (encode p x) (encode p x) = encode p x := by
    simp only [bitMedian,majoritySecondThird _ _ _ _ rfl rfl,Prod.mk.eta]
  simp [median,h₁,h₂,h₃,decode_encode]

theorem median_recombine : ∀ (p q r : Mode) (x y z : Choice),
    p ≠ q → p ≠ r → q ≠ r →
    median p (median p x y z) (median q x y z) (median r x y z) = median p x y z := by
  decide +kernel

private def relabelTable (a b c d : Choice) (x : Choice) : Choice :=
  if x.1 then (if x.2 then d else c) else (if x.2 then b else a)

private theorem recoding_table_complete : ∀ a b c d : Choice,
    (∀ x y : Choice, relabelTable a b c d x = relabelTable a b c d y → x = y) →
      ∃ p : Mode, ∀ x y z : Choice,
        relabelTable a b c d (median p x y z) =
          bitMedian (relabelTable a b c d x) (relabelTable a b c d y) (relabelTable a b c d z) := by
  decide +kernel

theorem recoding_modes_complete (f : Choice → Choice) (oneToOne : Function.Injective f) :
    ∃ p : Mode, ∀ x y z : Choice, f (median p x y z) = bitMedian (f x) (f y) (f z) := by
  have same : relabelTable (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true)) = f := by
    funext x
    obtain ⟨a,b⟩ := x
    cases a <;> cases b <;> rfl
  have proof := recoding_table_complete (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))
  simpa only [same] using proof (fun x y h => oneToOne (by simpa only [same] using h))

def Compatible (R : Choice → Choice → Prop) (p q : Mode) : Prop :=
  ∀ a b c x y z, R a x → R b y → R c z → R (median p a b c) (median q x y z)

theorem compatibility_recoded (R : Choice → Choice → Prop) (p q : Mode) :
    Compatible R p q ↔
      ∀ a b c x y z, R (decode p a) (decode q x) → R (decode p b) (decode q y) →
        R (decode p c) (decode q z) → R (decode p (bitMedian a b c)) (decode q (bitMedian x y z)) := by
  constructor
  · intro works a b c x y z h₁ h₂ h₃
    simpa only [median,encode_decode] using works _ _ _ _ _ _ h₁ h₂ h₃
  · intro works a b c x y z h₁ h₂ h₃
    exact works (encode p a) (encode p b) (encode p c) (encode q x) (encode q y) (encode q z)
      (by simpa only [decode_encode] using h₁) (by simpa only [decode_encode] using h₂)
      (by simpa only [decode_encode] using h₃)

theorem complete_column {R : Choice → Choice → Prop} {p q r s t : Mode}
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (first : Compatible R p s) (second : Compatible R q t) (third : Compatible R r t) :
    Compatible R p t := by
  intro a b c x y z h₁ h₂ h₃
  have merged := first _ _ _ _ _ _ (first _ _ _ _ _ _ h₁ h₂ h₃)
    (second _ _ _ _ _ _ h₁ h₂ h₃) (third _ _ _ _ _ _ h₁ h₂ h₃)
  rw [median_recombine _ _ _ _ _ _ pq pr qr,(median_repeat s _ _).2.2] at merged
  exact merged

theorem complete_row {R : Choice → Choice → Prop} {p q r s t : Mode}
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (first : Compatible R s p) (second : Compatible R t q) (third : Compatible R t r) :
    Compatible R t p :=
  fun a b c x y z h₁ h₂ h₃ =>
    complete_column (R := fun y x => R x y) pq pr qr
      (fun a b c x y z => first x y z a b c)
      (fun a b c x y z => second x y z a b c)
      (fun a b c x y z => third x y z a b c)
      x y z a b c h₁ h₂ h₃

def modeMedian (a b c : Mode) : Mode := if b = c then b else a

theorem modeMedian_repeat (a b : Mode) :
    modeMedian a a b = a ∧ modeMedian a b a = a ∧ modeMedian b a a = a := by
  by_cases eq : a = b
  · subst b; simp [modeMedian]
  · simp [modeMedian,eq,Ne.symm eq]

theorem compatibility_modeMedian (R : Choice → Choice → Prop)
    {p₁ p₂ p₃ q₁ q₂ q₃ : Mode}
    (h₁ : Compatible R p₁ q₁) (h₂ : Compatible R p₂ q₂) (h₃ : Compatible R p₃ q₃) :
    Compatible R (modeMedian p₁ p₂ p₃) (modeMedian q₁ q₂ q₃) := by
  unfold modeMedian
  by_cases p : p₂ = p₃
  · subst p₃
    rw [ite_eq_left rfl]
    by_cases q : q₂ = q₃
    · subst q₃
      rw [ite_eq_left rfl]
      exact h₂
    · rw [ite_eq_right q]
      by_cases a : q₁ = q₂
      · exact a.symm ▸ h₂
      · by_cases b : q₁ = q₃
        · exact b.symm ▸ h₃
        · exact complete_row a b q h₁ h₂ h₃
  · rw [ite_eq_right p]
    by_cases q : q₂ = q₃
    · subst q₃
      rw [ite_eq_left rfl]
      by_cases a : p₁ = p₂
      · exact a.symm ▸ h₂
      · by_cases b : p₁ = p₃
        · exact b.symm ▸ h₃
        · exact complete_column a b p h₁ h₂ h₃
    · rw [ite_eq_right q]
      exact h₁

def choices : List Choice := [(false,false),(false,true),(true,false),(true,true)]

theorem mem_choices (v : Choice) : v ∈ choices := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> simp [choices]

def choicePairs : List (Choice × Choice) :=
  choices.flatMap fun a => choices.map (fun b => (a,b))

theorem mem_choicePairs (e : Choice × Choice) : e ∈ choicePairs := by
  exact List.mem_flatMap.mpr ⟨e.1,mem_choices _,List.mem_map.mpr ⟨e.2,mem_choices _,rfl⟩⟩

def allowedPairs (R : Choice → Choice → Bool) : List (Choice × Choice) :=
  choicePairs.filter (fun e => R e.1 e.2)

theorem allowedPairs_spec (R : Choice → Choice → Bool) (a b : Choice) :
    (a,b) ∈ allowedPairs R ↔ R a b = true := by
  simp only [allowedPairs,List.mem_filter,mem_choicePairs,true_and]

def compatibilityCheck (R : Choice → Choice → Bool) (p q : Mode) : Bool :=
  if choicePairs.all (fun e => R e.1 e.2) then true else
    let allowed := allowedPairs R
    allowed.all fun a => allowed.all fun b => allowed.all fun c =>
      R (median p a.1 b.1 c.1) (median q a.2 b.2 c.2)

theorem compatibilityCheck_exact (R : Choice → Choice → Bool) (p q : Mode) :
    compatibilityCheck R p q = true ↔ Compatible (fun x y => R x y = true) p q := by
  by_cases full : choicePairs.all (fun e => R e.1 e.2) = true
  · refine ⟨fun _ a b c x y z _ _ _ => ?_,fun _ => by simp [compatibilityCheck,full]⟩
    exact List.all_eq_true.mp full (median p a b c,median q x y z) (mem_choicePairs _)
  · have out : compatibilityCheck R p q =
        (allowedPairs R).all (fun a => (allowedPairs R).all (fun b => (allowedPairs R).all (fun c =>
          R (median p a.1 b.1 c.1) (median q a.2 b.2 c.2)))) := by simp [compatibilityCheck,full]
    rw [out]
    constructor
    · intro yes a b c x y z h₁ h₂ h₃
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp yes (a,x)
        ((allowedPairs_spec R a x).mpr h₁)) (b,y) ((allowedPairs_spec R b y).mpr h₂))
        (c,z) ((allowedPairs_spec R c z).mpr h₃)
    · intro yes
      apply List.all_eq_true.mpr
      intro a ha
      apply List.all_eq_true.mpr
      intro b hb
      apply List.all_eq_true.mpr
      intro c hc
      exact yes _ _ _ _ _ _ ((allowedPairs_spec R ..).mp ha) ((allowedPairs_spec R ..).mp hb)
        ((allowedPairs_spec R ..).mp hc)

theorem allowedPairs_count (R : Choice → Choice → Bool) : (allowedPairs R).length ≤ 16 :=
  List.length_filter_le _ _

theorem compatibility_checks_count (R : Choice → Choice → Bool) :
    ((allowedPairs R).flatMap fun a => (allowedPairs R).flatMap fun b =>
      (allowedPairs R).map (fun c => (a,b,c))).length ≤ 4096 := by
  have cost : ((allowedPairs R).flatMap fun a => (allowedPairs R).flatMap fun b =>
        (allowedPairs R).map (fun c => (a,b,c))).length = (allowedPairs R).length ^ 3 := by
    simp [List.length_flatMap,List.map_const',List.sum_replicate,pow_succ,Nat.mul_comm]
  rw [cost]
  exact Nat.pow_le_pow_left (allowedPairs_count R) 3

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding

