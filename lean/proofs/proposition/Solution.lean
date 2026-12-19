import Target

private def validSet (g : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ioo 0 g).powerset.filter fun A =>
    (∀ x ∈ A, ∀ y ∈ A, x + y < g → x + y ∈ A) ∧
    (∀ x ∈ A, ∀ y ∈ A, x + y ≠ g)

private lemma mem_validSet {g : ℕ} {A : Finset ℕ} :
    A ∈ validSet g ↔
      A ⊆ Finset.Ioo 0 g ∧
      (∀ x ∈ A, ∀ y ∈ A, x + y < g → x + y ∈ A) ∧
      (∀ x ∈ A, ∀ y ∈ A, x + y ≠ g) := by
  simp [validSet, Finset.mem_powerset]

private def toSubmonoid (g : ℕ) (A : Finset ℕ) (hA : A ∈ validSet g) : AddSubmonoid ℕ where
  carrier := {m : ℕ | m = 0 ∨ m ∈ A ∨ g < m}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    rcases (mem_validSet.mp hA) with ⟨_, hadd, hne⟩
    rcases ha with rfl | ha | ha
    · simpa using hb
    · rcases hb with rfl | hb | hb
      · simpa using Or.inr (Or.inl ha)
      · have hne' : a + b ≠ g := hne a ha b hb
        by_cases hlt : a + b < g
        · exact Or.inr (Or.inl (hadd a ha b hb hlt))
        · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr (by omega))

private lemma cond_iff {n : ℕ} (hn : 1 ≤ n) (S : AddSubmonoid ℕ) :
    IsLeast {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S} n ↔
      (n - 1 ∉ S) ∧ (∀ m : ℕ, n ≤ m → m ∈ S) := by
  constructor
  · rintro ⟨hmem, hlb⟩
    refine ⟨?_, hmem⟩
    intro hprev
    have h1 : n - 1 ∈ {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S} := by
      intro m hm
      by_cases h : m = n - 1
      · rwa [h]
      · exact hmem m (by omega)
    have hle := hlb h1
    omega
  · rintro ⟨hnot, htail⟩
    refine ⟨htail, ?_⟩
    intro c hc
    by_contra hlt
    exact hnot (hc (n - 1) (by omega))

private lemma ncard_eq_validSet_card {n : ℕ} (hn : 2 ≤ n) :
    Set.ncard {S : AddSubmonoid ℕ | IsLeast {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S} n} =
      (validSet (n - 1)).card := by
  classical
  let g := n - 1
  have hg : 1 ≤ g := by omega
  let T : Set (AddSubmonoid ℕ) := {S : AddSubmonoid ℕ | IsLeast {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S} n}
  let φ : {A // A ∈ validSet g} → AddSubmonoid ℕ := fun x => toSubmonoid g x.1 x.2
  have hrange : Set.range φ = T := by
    ext S
    simp only [Set.mem_range, T, Set.mem_ofPred_eq, cond_iff (by omega : 1 ≤ n)]
    constructor
    · rintro ⟨⟨A, hA⟩, rfl⟩
      have hsub := (mem_validSet.mp hA).1
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases hmem with h0 | h1 | h2
        · omega
        · have := Finset.mem_Ioo.mp (hsub h1)
          omega
        · omega
      · intro m hm
        exact Or.inr (Or.inr (by omega))
    · rintro ⟨hnot, htail⟩
      let A : Finset ℕ := (Finset.Ioo 0 g).filter (fun m => m ∈ S)
      have hA : A ∈ validSet g := by
        rw [mem_validSet]
        refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
        · intro x hx y hy hlt
          simp only [A, Finset.mem_filter, Finset.mem_Ioo] at hx hy ⊢
          exact ⟨⟨by omega, hlt⟩, S.add_mem hx.2 hy.2⟩
        · intro x hx y hy heq
          simp only [A, Finset.mem_filter, Finset.mem_Ioo] at hx hy
          have hmem : g ∈ S := by
            rw [← heq]
            exact S.add_mem hx.2 hy.2
          exact hnot hmem
      refine ⟨⟨A, hA⟩, ?_⟩
      ext m
      change (m = 0 ∨ m ∈ A ∨ g < m) ↔ m ∈ S
      simp only [A, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro (rfl | ⟨_, hm⟩ | hgt)
        · exact S.zero_mem
        · exact hm
        · exact htail m (by omega)
      · intro hm
        by_cases h0 : m = 0
        · exact Or.inl h0
        · by_cases hlt : m < g
          · exact Or.inr (Or.inl ⟨⟨by omega, hlt⟩, hm⟩)
          · by_cases heq : m = g
            · exfalso
              have hmg : m = n - 1 := heq
              exact hnot (hmg ▸ hm)
            · exact Or.inr (Or.inr (by omega))
  have hinj : Function.Injective φ := by
    rintro ⟨A, hA⟩ ⟨B, hB⟩ h
    apply Subtype.ext
    ext m
    have hm : m ∈ toSubmonoid g A hA ↔ m ∈ toSubmonoid g B hB := by
      change m ∈ φ ⟨A, hA⟩ ↔ m ∈ φ ⟨B, hB⟩
      rw [h]
    change (m = 0 ∨ m ∈ A ∨ g < m) ↔ (m = 0 ∨ m ∈ B ∨ g < m) at hm
    have hsubA := (mem_validSet.mp hA).1
    have hsubB := (mem_validSet.mp hB).1
    constructor
    · intro h1
      have hbounds := Finset.mem_Ioo.mp (hsubA h1)
      rcases hm.mp (Or.inr (Or.inl h1)) with h0 | h2 | hgt
      · omega
      · exact h2
      · omega
    · intro h1
      have hbounds := Finset.mem_Ioo.mp (hsubB h1)
      rcases hm.mpr (Or.inr (Or.inl h1)) with h0 | h2 | hgt
      · omega
      · exact h2
      · omega
  change T.ncard = (validSet g).card
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma validSet_lower (g : ℕ) :
    2 ^ (g - g / 2 - 1) ≤ (validSet g).card := by
  have hsub : (Finset.Ioo (g / 2) g).powerset ⊆ validSet g := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    rw [mem_validSet]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have := Finset.mem_Ioo.mp (hA hx)
      exact Finset.mem_Ioo.mpr ⟨by omega, this.2⟩
    · intro x hx y hy hlt
      have hx' := Finset.mem_Ioo.mp (hA hx)
      have hy' := Finset.mem_Ioo.mp (hA hy)
      omega
    · intro x hx y hy heq
      have hx' := Finset.mem_Ioo.mp (hA hx)
      have hy' := Finset.mem_Ioo.mp (hA hy)
      omega
  have hcard : (Finset.Ioo (g / 2) g).powerset.card ≤ (validSet g).card :=
    Finset.card_le_card hsub
  rw [Finset.card_powerset, Nat.card_Ioo] at hcard
  exact hcard

private lemma sqrt2_pow_two_mul (k : ℕ) :
    (Real.sqrt 2) ^ (2 * k) = (2 : ℝ) ^ k := by
  rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma one_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma two_pow_le_sqrt2_pow {k g : ℕ} (h : 2 * k ≤ g) :
    (2 : ℝ) ^ k ≤ (Real.sqrt 2) ^ g := by
  rw [← sqrt2_pow_two_mul]
  exact pow_le_pow_right₀ one_le_sqrt2 h

private lemma lower_bound_real {n : ℕ} (hn : 4 ≤ n) :
    (1 / 4 : ℝ) * (Real.sqrt 2) ^ n ≤ ((validSet (n - 1)).card : ℝ) := by
  have h1 : (2 : ℝ) ^ (n - 1 - (n - 1) / 2 - 1) ≤ ((validSet (n - 1)).card : ℝ) := by
    exact_mod_cast validSet_lower (n - 1)
  have h2 : n ≤ 2 * (n - 1 - (n - 1) / 2 - 1) + 4 := by omega
  have hpow : (Real.sqrt 2) ^ n ≤ (Real.sqrt 2) ^ (2 * (n - 1 - (n - 1) / 2 - 1) + 4) :=
    pow_le_pow_right₀ one_le_sqrt2 h2
  rw [pow_add, sqrt2_pow_two_mul] at hpow
  have h4 : (Real.sqrt 2) ^ 4 = (4 : ℝ) := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, sqrt2_pow_two_mul]
    norm_num
  rw [h4] at hpow
  linarith

private def validMin (g a : ℕ) : Finset (Finset ℕ) :=
  (validSet g).filter fun A => a ∈ A ∧ ∀ x ∈ A, a ≤ x

private lemma validSet_card_le_sum_validMin (g : ℕ) :
    (validSet g).card ≤ 1 + ∑ a ∈ Finset.Ioo 0 g, (validMin g a).card := by
  have hsub : validSet g ⊆ {∅} ∪ (Finset.Ioo 0 g).biUnion (validMin g) := by
    intro A hA
    by_cases hne : A.Nonempty
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨A.min' hne, ?_, ?_⟩
      · exact (mem_validSet.mp hA).1 (Finset.min'_mem A hne)
      · rw [validMin, Finset.mem_filter]
        exact ⟨hA, Finset.min'_mem A hne, fun x hx => Finset.min'_le A x hx⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  calc (validSet g).card
      ≤ ({∅} ∪ (Finset.Ioo 0 g).biUnion (validMin g)).card := Finset.card_le_card hsub
    _ ≤ ({∅} : Finset (Finset ℕ)).card + ((Finset.Ioo 0 g).biUnion (validMin g)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ a ∈ Finset.Ioo 0 g, (validMin g a).card := by
        simp only [Finset.card_singleton]
        exact Nat.add_le_add_left Finset.card_biUnion_le 1

private lemma validMin_mul_mem {g a : ℕ} {A : Finset ℕ} (hA : A ∈ validMin g a) :
    ∀ k : ℕ, 1 ≤ k → k * a < g → k * a ∈ A := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hlt
    rw [validMin, Finset.mem_filter] at hA
    rcases mem_validSet.mp hA.1 with ⟨_, hadd, _⟩
    by_cases hk : k = 0
    · subst hk; simpa using hA.2.1
    · have hprev := ih (by omega) (by nlinarith)
      have heq : (k + 1) * a = k * a + a := by ring
      rw [heq]
      exact hadd (k * a) hprev a hA.2.1 (by omega)

private lemma validMin_not_dvd {g a : ℕ} (ha : a ∈ Finset.Ioo 0 g)
    (hdvd : a ∣ g) : validMin g a = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro A hA
  have hbounds := Finset.mem_Ioo.mp ha
  rcases hdvd with ⟨k, hk⟩
  have hk2 : 2 ≤ k := by nlinarith
  have h1 : (k - 1) * a < g := by
    have : (k - 1) * a + a = k * a := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    nlinarith
  have hmem := validMin_mul_mem hA (k - 1) (by omega) h1
  rw [validMin, Finset.mem_filter] at hA
  have hne := (mem_validSet.mp hA.1).2.2 ((k - 1) * a) hmem a hA.2.1
  apply hne
  have : (k - 1) * a + a = k * a := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
  linarith

private lemma validMin_q1_card {g a : ℕ} :
    (validMin g a).card ≤ 2 ^ (g - a - 1) := by
  have hmap : ∀ A ∈ validMin g a, A.erase a ∈ (Finset.Ioo a g).powerset := by
    intro A hA
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_erase] at hx
    rw [validMin, Finset.mem_filter] at hA
    have hsub := (mem_validSet.mp hA.1).1
    have h1 := Finset.mem_Ioo.mp (hsub hx.2)
    have h2 := hA.2.2 x hx.2
    exact Finset.mem_Ioo.mpr ⟨by omega, h1.2⟩
  have hinj : Set.InjOn (fun A : Finset ℕ => A.erase a) (validMin g a : Set (Finset ℕ)) := by
    intro A hA B hB heq
    rw [Finset.mem_coe, validMin, Finset.mem_filter] at hA hB
    dsimp only at heq
    rw [← Finset.insert_erase hA.2.1, ← Finset.insert_erase hB.2.1, heq]
  calc (validMin g a).card
      = ((validMin g a).image (fun A => A.erase a)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ioo a g).powerset.card := Finset.card_le_card (by
        intro B hB
        rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
        exact hmap A hA)
    _ = 2 ^ (g - a - 1) := by rw [Finset.card_powerset, Nat.card_Ioo]

private lemma card_le_prod_of_injOn {α β : Type*} [DecidableEq β]
    {S : Finset α} {I : Finset ℕ} {T : ℕ → Finset β} {F : α → ℕ → β}
    (hmem : ∀ x ∈ S, ∀ i ∈ I, F x i ∈ T i)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, F x i = F y i) → x = y) :
    S.card ≤ ∏ i ∈ I, (T i).card := by
  classical
  let G : α → ∀ i ∈ I, β := fun x i _ => F x i
  have hG : Set.MapsTo G (S : Set α) ((I.pi fun i => T i) : Set (∀ i ∈ I, β)) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_pi]
    exact fun i hi => hmem x hx i hi
  have hGinj : Set.InjOn G (S : Set α) := by
    intro x hx y hy hxy
    apply hinj x hx y hy
    intro i hi
    exact congrFun (congrFun hxy i) hi
  calc S.card
      ≤ (I.pi fun i => T i).card := Finset.card_le_card_of_injOn G hG hGinj
    _ = ∏ i ∈ I, (T i).card := Finset.card_pi I (fun i => T i)

private lemma validMin_add_a_mem {g a : ℕ} {A : Finset ℕ} (hA : A ∈ validMin g a)
    {x : ℕ} (hx : x ∈ A) (hlt : x + a < g) : x + a ∈ A := by
  rw [validMin, Finset.mem_filter] at hA
  exact (mem_validSet.mp hA.1).2.1 x hx a hA.2.1 hlt

private lemma validMin_mod_r_notMem {g a : ℕ} {A : Finset ℕ} (hA : A ∈ validMin g a)
    (ha0 : 0 < a) {x : ℕ} (hmod : x % a = g % a) : x ∉ A := by
  intro hx
  rw [validMin, Finset.mem_filter] at hA
  have hsub := (mem_validSet.mp hA.1).1
  have hxb := Finset.mem_Ioo.mp (hsub hx)
  have hxa := hA.2.2 x hx
  have h1 := Nat.div_add_mod x a
  have h2 := Nat.div_add_mod g a
  have hdiv : x / a < g / a := by nlinarith
  have hk : 1 ≤ g / a - x / a := by omega
  have h3 : (g / a - x / a) * a + (x / a) * a = (g / a) * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdiv)]
  have h4 : 1 ≤ x / a := by
    have hlt := Nat.mod_lt x ha0
    nlinarith
  have hka_lt : (g / a - x / a) * a < g := by nlinarith
  have hmem := validMin_mul_mem (by rw [validMin, Finset.mem_filter]; exact hA) (g / a - x / a) hk hka_lt
  have hne := (mem_validSet.mp hA.1).2.2 x hx ((g / a - x / a) * a) hmem
  apply hne
  nlinarith

private def classCount (a L : ℕ) (A : Finset ℕ) (c : ℕ) : ℕ :=
  ((Finset.Icc 1 L).filter fun k => c + k * a ∈ A).card

private lemma classCount_le (a L : ℕ) (A : Finset ℕ) (c : ℕ) :
    classCount a L A c ≤ L := by
  calc ((Finset.Icc 1 L).filter _).card ≤ (Finset.Icc 1 L).card := Finset.card_filter_le _ _
    _ = L := by simp

private lemma classCount_mem_iff {g a c k : ℕ} {A : Finset ℕ}
    (hA : A ∈ validMin g a) (hc : c < a)
    (hk1 : 1 ≤ k) (hk2 : c + k * a < g) :
    let L := if c < g % a then g / a else g / a - 1
    (c + k * a ∈ A ↔ L - classCount a L A c < k) := by
  intro L
  have ha0 : 0 < a := by omega
  have hmod : g % a < a := Nat.mod_lt g ha0
  have hg : g = (g / a) * a + g % a := by rw [mul_comm]; exact (Nat.div_add_mod g a).symm
  have hq1 : 1 ≤ g / a := by nlinarith
  have hL : ∀ m : ℕ, 1 ≤ m → (c + m * a < g ↔ m ≤ L) := by
    intro m _
    dsimp only [L]
    split_ifs with hlt
    · constructor <;> intro h <;> nlinarith
    · constructor
      · intro h
        have : m < g / a := by nlinarith
        omega
      · intro h
        have hm1 : m + 1 ≤ g / a := by omega
        have hmul : m * a + a ≤ (g / a) * a := by
          have := Nat.mul_le_mul_right a hm1
          linarith
        omega
  have hkL : k ≤ L := (hL k hk1).mp hk2
  have hup : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ L →
      c + m₁ * a ∈ A → c + m₂ * a ∈ A := by
    intro m₁ m₂ hm1 hle hm2 hmem
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simpa using hmem
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      have heq : c + (m₁ + (d + 1)) * a = (c + (m₁ + d) * a) + a := by ring
      have hlt' : (c + (m₁ + d) * a) + a < g := by
        rw [← heq]
        exact (hL (m₁ + (d + 1)) (by omega)).mpr hm2
      rw [heq]
      exact validMin_add_a_mem hA hprev hlt'
  let S := (Finset.Icc 1 L).filter fun m => c + m * a ∈ A
  have hcard : S.card = classCount a L A c := rfl
  have hS_le : S.card ≤ L := classCount_le a L A c
  constructor
  · intro hmem
    have hsub : Finset.Icc k L ⊆ S := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hm.2⟩, hup k m hk1 hm.1 hm.2 hmem⟩
    have hc1 : (Finset.Icc k L).card ≤ S.card := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hc1
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.Icc (k + 1) L := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]
      refine ⟨?_, hm.1.2⟩
      by_contra hlt'
      have hmk : m ≤ k := by omega
      exact hnot (hup m k hm.1.1 hmk hkL hm.2)
    have hc1 : S.card ≤ (Finset.Icc (k + 1) L).card := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at hc1
    omega

private lemma validMin_card_le_pow {g a : ℕ} (ha : a ∈ Finset.Ioo 0 g) :
    (validMin g a).card ≤ (g / a + 1) ^ a := by
  have hbounds := Finset.mem_Ioo.mp ha
  have hle : (validMin g a).card ≤ ∏ _c ∈ Finset.Ioo 0 a, (Finset.range (g / a + 1)).card := by
    apply card_le_prod_of_injOn (F := fun A c => classCount a (if c < g % a then g / a else g / a - 1) A c)
    · intro A _ c _
      rw [Finset.mem_range]
      have h1 := classCount_le a (if c < g % a then g / a else g / a - 1) A c
      have h2 : (if c < g % a then g / a else g / a - 1) ≤ g / a := by
        split_ifs
        · exact le_rfl
        · exact Nat.sub_le _ _
      exact Nat.lt_succ_of_le (le_trans h1 h2)
    · intro A hA B hB heq
      ext x
      by_cases hx : x ∈ Finset.Ioo 0 g
      · have hxb := Finset.mem_Ioo.mp hx
        by_cases hxa : x < a
        · rw [validMin, Finset.mem_filter] at hA hB
          exact iff_of_false (fun h => by linarith [hA.2.2 x h]) (fun h => by linarith [hB.2.2 x h])
        · by_cases hmod0 : x % a = 0
          · have hk : 1 ≤ x / a := by have := Nat.div_add_mod x a; nlinarith
            have hmul : (x / a) * a = x := by have := Nat.div_add_mod x a; linarith
            have hmA := validMin_mul_mem hA (x / a) hk (by omega)
            have hmB := validMin_mul_mem hB (x / a) hk (by omega)
            rw [hmul] at hmA hmB
            exact iff_of_true hmA hmB
          · have hc : x % a ∈ Finset.Ioo 0 a :=
              Finset.mem_Ioo.mpr ⟨by omega, Nat.mod_lt x hbounds.1⟩
            have hk : 1 ≤ x / a := by
              have h1 := Nat.div_add_mod x a
              have h2 := Nat.mod_lt x hbounds.1
              nlinarith
            have hx_eq : x % a + (x / a) * a = x := by have := Nat.div_add_mod x a; linarith
            have hA_iff := classCount_mem_iff hA (Nat.mod_lt x hbounds.1) hk (by omega)
            have hB_iff := classCount_mem_iff hB (Nat.mod_lt x hbounds.1) hk (by omega)
            dsimp only at hA_iff hB_iff
            rw [hx_eq] at hA_iff hB_iff
            rw [hA_iff, hB_iff, heq (x % a) hc]
      · rw [validMin, Finset.mem_filter] at hA hB
        have h1 := (mem_validSet.mp hA.1).1
        have h2 := (mem_validSet.mp hB.1).1
        exact iff_of_false (fun h => hx (h1 h)) (fun h => hx (h2 h))
  simp only [Finset.card_range, Finset.prod_const, Nat.card_Ioo] at hle
  have hpow : (g / a + 1) ^ (a - 0 - 1) ≤ (g / a + 1) ^ a := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  exact le_trans hle hpow

private def validPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter fun p =>
    p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 ≤ L + 1

private lemma validPairs_card_1 : (validPairs 1).card = 4 := by decide
private lemma validPairs_card_2 : (validPairs 2).card = 8 := by decide
private lemma validPairs_card_3 : (validPairs 3).card = 13 := by decide
private lemma validPairs_card_4 : (validPairs 4).card = 19 := by decide
private lemma validPairs_card_5 : (validPairs 5).card = 26 := by decide

private lemma pair_low_mem_validPairs {g a c : ℕ} {A : Finset ℕ}
    (hA : A ∈ validMin g a) (ha0 : 0 < a) (hc1 : 0 < c) (hc2 : c < g % a) :
    (classCount a (g / a) A c, classCount a (g / a) A (g % a - c)) ∈ validPairs (g / a) := by
  have hr_lt : g % a < a := Nat.mod_lt g ha0
  have hg : g = (g / a) * a + g % a := by rw [mul_comm]; exact (Nat.div_add_mod g a).symm
  rw [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨Nat.lt_succ_of_le (classCount_le _ _ _ _),
           Nat.lt_succ_of_le (classCount_le _ _ _ _)⟩, ?_⟩
  by_cases hu : classCount a (g / a) A c = 0
  · exact Or.inl hu
  · by_cases hv : classCount a (g / a) A (g % a - c) = 0
    · exact Or.inr (Or.inl hv)
    · right; right
      by_contra hgt
      have hu_le := classCount_le a (g / a) A c
      have hv_le := classCount_le a (g / a) A (g % a - c)
      let k1 := g / a + 1 - classCount a (g / a) A c
      let k2 := g / a - k1
      have hk1_mul : k1 * a ≤ (g / a) * a := Nat.mul_le_mul_right a (by omega)
      have hk2_mul : k2 * a ≤ (g / a) * a := Nat.mul_le_mul_right a (by omega)
      have hk1_lt : c + k1 * a < g := by omega
      have hk2_lt : (g % a - c) + k2 * a < g := by omega
      have hiff1 := classCount_mem_iff hA (by omega : c < a) (by omega : 1 ≤ k1) hk1_lt
      have hiff2 := classCount_mem_iff hA (by omega : g % a - c < a) (by omega : 1 ≤ k2) hk2_lt
      dsimp only at hiff1 hiff2
      rw [ite_eq_left (by omega : c < g % a)] at hiff1
      rw [ite_eq_left (by omega : g % a - c < g % a)] at hiff2
      have hm1 : c + k1 * a ∈ A := hiff1.mpr (by omega)
      have hm2 : (g % a - c) + k2 * a ∈ A := hiff2.mpr (by omega)
      rw [validMin, Finset.mem_filter] at hA
      have hne := (mem_validSet.mp hA.1).2.2 _ hm1 _ hm2
      apply hne
      have hsum : (k1 + k2) * a = (g / a) * a := by
        have : k1 + k2 = g / a := by omega
        rw [this]
      have hadd : k1 * a + k2 * a = (g / a) * a := by rw [← Nat.add_mul, hsum]
      omega

private lemma pair_high_mem_validPairs {g a c : ℕ} {A : Finset ℕ}
    (hA : A ∈ validMin g a) (ha0 : 0 < a) (hq2 : 2 ≤ g / a)
    (hc1 : g % a < c) (hc2 : c < a) :
    (classCount a (g / a - 1) A c, classCount a (g / a - 1) A (a + g % a - c)) ∈
      validPairs (g / a - 1) := by
  have hr_lt : g % a < a := Nat.mod_lt g ha0
  have hg : g = (g / a) * a + g % a := by rw [mul_comm]; exact (Nat.div_add_mod g a).symm
  rw [validPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨⟨Nat.lt_succ_of_le (classCount_le _ _ _ _),
           Nat.lt_succ_of_le (classCount_le _ _ _ _)⟩, ?_⟩
  by_cases hu : classCount a (g / a - 1) A c = 0
  · exact Or.inl hu
  · by_cases hv : classCount a (g / a - 1) A (a + g % a - c) = 0
    · exact Or.inr (Or.inl hv)
    · right; right
      by_contra hgt
      have hu_le := classCount_le a (g / a - 1) A c
      have hv_le := classCount_le a (g / a - 1) A (a + g % a - c)
      let k1 := g / a - classCount a (g / a - 1) A c
      let k2 := (g / a - 1) - k1
      have hk1_mul : k1 * a + a ≤ (g / a) * a := by
        have := Nat.mul_le_mul_right a (by omega : k1 + 1 ≤ g / a)
        linarith
      have hk2_mul : k2 * a + a ≤ (g / a) * a := by
        have := Nat.mul_le_mul_right a (by omega : k2 + 1 ≤ g / a)
        linarith
      have hk1_lt : c + k1 * a < g := by omega
      have hk2_lt : (a + g % a - c) + k2 * a < g := by omega
      have hiff1 := classCount_mem_iff hA hc2 (by omega : 1 ≤ k1) hk1_lt
      have hiff2 := classCount_mem_iff hA (by omega : a + g % a - c < a) (by omega : 1 ≤ k2) hk2_lt
      dsimp only at hiff1 hiff2
      rw [ite_eq_right (by omega : ¬c < g % a)] at hiff1
      rw [ite_eq_right (by omega : ¬a + g % a - c < g % a)] at hiff2
      have hm1 : c + k1 * a ∈ A := hiff1.mpr (by omega)
      have hm2 : (a + g % a - c) + k2 * a ∈ A := hiff2.mpr (by omega)
      rw [validMin, Finset.mem_filter] at hA
      have hne := (mem_validSet.mp hA.1).2.2 _ hm1 _ hm2
      apply hne
      have hsum : (k1 + k2 + 1) * a = (g / a) * a := by
        have : k1 + k2 + 1 = g / a := by omega
        rw [this]
      have hadd : k1 * a + k2 * a + a = (g / a) * a := by
        rw [← hsum]
        ring
      omega

private lemma validMin_paired_card {g a : ℕ} (ha : a ∈ Finset.Ioo 0 g)
    (hq2 : 2 ≤ g / a) (hr0 : 0 < g % a) :
    (validMin g a).card ≤
      (validPairs (g / a)).card ^ ((g % a - 1) / 2) *
      (validPairs (g / a - 1)).card ^ ((a - g % a - 1) / 2) *
      (g / a + 1) ^ 2 := by
  set q := g / a with hq_def
  set r := g % a with hr_def
  have hbounds := Finset.mem_Ioo.mp ha
  have hr_lt : r < a := Nat.mod_lt g hbounds.1
  let I_low : Finset ℕ := Finset.Ioo 0 ((r + 1) / 2)
  let I_high : Finset ℕ := Finset.Ioo r ((a + r + 1) / 2)
  let I_self : Finset ℕ :=
    (if r % 2 = 0 then {r / 2} else ∅) ∪ (if (a + r) % 2 = 0 then {(a + r) / 2} else ∅)
  let I : Finset ℕ := I_low ∪ I_high ∪ I_self
  let F : Finset ℕ → ℕ → ℕ × ℕ := fun A c =>
    if c ∈ I_low then (classCount a q A c, classCount a q A (r - c))
    else if c ∈ I_high then (classCount a (q - 1) A c, classCount a (q - 1) A (a + r - c))
    else (classCount a (if c < r then q else q - 1) A c, 0)
  let T : ℕ → Finset (ℕ × ℕ) := fun c =>
    if c ∈ I_low then validPairs q
    else if c ∈ I_high then validPairs (q - 1)
    else (Finset.range (q + 1)) ×ˢ {0}
  have hdisj_lh : Disjoint I_low I_high := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [I_low, I_high, Finset.mem_Ioo] at hc1 hc2
    omega
  have hdisj_ls : Disjoint I_low I_self := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [I_low, I_self, Finset.mem_Ioo, Finset.mem_union] at hc1 hc2
    rcases hc2 with h1 | h2 <;> (split_ifs at * <;> (simp_all; try omega))
  have hdisj_hs : Disjoint I_high I_self := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [I_high, I_self, Finset.mem_Ioo, Finset.mem_union] at hc1 hc2
    rcases hc2 with h1 | h2 <;> (split_ifs at * <;> (simp_all; try omega))
  have hmem : ∀ A ∈ validMin g a, ∀ c ∈ I, F A c ∈ T c := by
    intro A hA c _
    dsimp only [F, T]
    by_cases h1 : c ∈ I_low
    · simp only [h1, ↓reduceIte]
      have h1b := Finset.mem_Ioo.mp h1
      exact pair_low_mem_validPairs hA hbounds.1 h1b.1 (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c ∈ I_high
      · simp only [h2, ↓reduceIte]
        have h2b := Finset.mem_Ioo.mp h2
        exact pair_high_mem_validPairs hA hbounds.1 hq2 h2b.1 (by omega)
      · simp only [h2, ↓reduceIte, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
        refine ⟨?_, trivial⟩
        have hle := classCount_le a (if c < r then q else q - 1) A c
        have hle2 : (if c < r then q else q - 1) ≤ q := by split_ifs <;> omega
        omega
  have hinj : ∀ A ∈ validMin g a, ∀ B ∈ validMin g a, (∀ c ∈ I, F A c = F B c) → A = B := by
    intro A hA B hB heq
    have hcount_eq : ∀ c ∈ Finset.Ioo 0 a, c ≠ r →
        classCount a (if c < r then q else q - 1) A c =
        classCount a (if c < r then q else q - 1) B c := by
      intro c hc hne_r
      have hcb := Finset.mem_Ioo.mp hc
      by_cases hlt_r : c < r
      · simp only [hlt_r, ↓reduceIte]
        by_cases h1 : c < (r + 1) / 2
        · have hcI : c ∈ I_low := Finset.mem_Ioo.mpr ⟨hcb.1, h1⟩
          have hF := heq c (Finset.mem_union_left _ (Finset.mem_union_left _ hcI))
          simp only [F, hcI, ↓reduceIte] at hF
          exact congrArg Prod.fst hF
        · by_cases h2 : 2 * c = r
          · have hrev : r % 2 = 0 := by omega
            have hceq : c = r / 2 := by omega
            have hcS : c ∈ I_self := by
              simp only [I_self, Finset.mem_union, hrev, ↓reduceIte, Finset.mem_singleton]
              exact Or.inl hceq
            have hF := heq c (Finset.mem_union_right _ hcS)
            have hn1 : c ∉ I_low := Finset.disjoint_right.mp hdisj_ls hcS
            have hn2 : c ∉ I_high := Finset.disjoint_right.mp hdisj_hs hcS
            simp only [F, hn1, hn2, hlt_r, ↓reduceIte] at hF
            exact congrArg Prod.fst hF
          · have hdI : r - c ∈ I_low := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
            have hF := heq (r - c) (Finset.mem_union_left _ (Finset.mem_union_left _ hdI))
            simp only [F, hdI, ↓reduceIte] at hF
            have hrc : r - (r - c) = c := by omega
            rw [hrc] at hF
            exact congrArg Prod.snd hF
      · simp only [hlt_r, ↓reduceIte]
        have hgt_r : r < c := by omega
        by_cases h1 : c < (a + r + 1) / 2
        · have hcI : c ∈ I_high := Finset.mem_Ioo.mpr ⟨hgt_r, h1⟩
          have hF := heq c (Finset.mem_union_left _ (Finset.mem_union_right _ hcI))
          have hn1 : c ∉ I_low := Finset.disjoint_right.mp hdisj_lh hcI
          simp only [F, hn1, hcI, ↓reduceIte] at hF
          exact congrArg Prod.fst hF
        · by_cases h2 : 2 * c = a + r
          · have hrev : (a + r) % 2 = 0 := by omega
            have hceq : c = (a + r) / 2 := by omega
            have hcS : c ∈ I_self := by
              simp only [I_self, Finset.mem_union, hrev, ↓reduceIte, Finset.mem_singleton]
              exact Or.inr hceq
            have hF := heq c (Finset.mem_union_right _ hcS)
            have hn1 : c ∉ I_low := Finset.disjoint_right.mp hdisj_ls hcS
            have hn2 : c ∉ I_high := Finset.disjoint_right.mp hdisj_hs hcS
            simp only [F, hn1, hn2, hlt_r, ↓reduceIte] at hF
            exact congrArg Prod.fst hF
          · have hdI : a + r - c ∈ I_high := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
            have hF := heq (a + r - c) (Finset.mem_union_left _ (Finset.mem_union_right _ hdI))
            have hn1 : a + r - c ∉ I_low := Finset.disjoint_right.mp hdisj_lh hdI
            simp only [F, hn1, hdI, ↓reduceIte] at hF
            have hrc : a + r - (a + r - c) = c := by omega
            rw [hrc] at hF
            exact congrArg Prod.snd hF
    ext x
    by_cases hx : x ∈ Finset.Ioo 0 g
    · have hxb := Finset.mem_Ioo.mp hx
      by_cases hxa : x < a
      · rw [validMin, Finset.mem_filter] at hA hB
        exact iff_of_false (fun h => by linarith [hA.2.2 x h]) (fun h => by linarith [hB.2.2 x h])
      · by_cases hmod0 : x % a = 0
        · have hk : 1 ≤ x / a := by have := Nat.div_add_mod x a; nlinarith
          have hmul : (x / a) * a = x := by have := Nat.div_add_mod x a; linarith
          have hmA := validMin_mul_mem hA (x / a) hk (by omega)
          have hmB := validMin_mul_mem hB (x / a) hk (by omega)
          rw [hmul] at hmA hmB
          exact iff_of_true hmA hmB
        · by_cases hmodr : x % a = r
          · exact iff_of_false (validMin_mod_r_notMem hA hbounds.1 hmodr)
                               (validMin_mod_r_notMem hB hbounds.1 hmodr)
          · have hc : x % a ∈ Finset.Ioo 0 a :=
              Finset.mem_Ioo.mpr ⟨by omega, Nat.mod_lt x hbounds.1⟩
            have hk : 1 ≤ x / a := by
              have h1 := Nat.div_add_mod x a
              have h2 := Nat.mod_lt x hbounds.1
              nlinarith
            have hx_eq : x % a + (x / a) * a = x := by have := Nat.div_add_mod x a; linarith
            have hA_iff := classCount_mem_iff hA (Nat.mod_lt x hbounds.1) hk (by omega)
            have hB_iff := classCount_mem_iff hB (Nat.mod_lt x hbounds.1) hk (by omega)
            dsimp only at hA_iff hB_iff
            rw [hx_eq] at hA_iff hB_iff
            rw [hA_iff, hB_iff, hcount_eq (x % a) hc hmodr]
    · rw [validMin, Finset.mem_filter] at hA hB
      have h1 := (mem_validSet.mp hA.1).1
      have h2 := (mem_validSet.mp hB.1).1
      exact iff_of_false (fun h => hx (h1 h)) (fun h => hx (h2 h))
  have hprod := card_le_prod_of_injOn hmem hinj
  have hdisj_lhs : Disjoint (I_low ∪ I_high) I_self := Finset.disjoint_union_left.mpr ⟨hdisj_ls, hdisj_hs⟩
  have hpeq : ∏ c ∈ I, (T c).card =
      (∏ c ∈ I_low, (T c).card) * (∏ c ∈ I_high, (T c).card) * (∏ c ∈ I_self, (T c).card) := by
    simp only [I, Finset.prod_union hdisj_lhs, Finset.prod_union hdisj_lh]
  rw [hpeq] at hprod
  have hp1 : ∏ c ∈ I_low, (T c).card = (validPairs q).card ^ ((r - 1) / 2) := by
    have : ∀ c ∈ I_low, (T c).card = (validPairs q).card := fun c hc => by simp [T, hc]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    congr 1
    simp only [I_low, Nat.card_Ioo]
    omega
  have hp2 : ∏ c ∈ I_high, (T c).card = (validPairs (q - 1)).card ^ ((a - r - 1) / 2) := by
    have : ∀ c ∈ I_high, (T c).card = (validPairs (q - 1)).card := fun c hc => by
      have hn : c ∉ I_low := Finset.disjoint_right.mp hdisj_lh hc
      simp [T, hn, hc]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    congr 1
    simp only [I_high, Nat.card_Ioo]
    omega
  have hp3 : ∏ c ∈ I_self, (T c).card ≤ (q + 1) ^ 2 := by
    have h1 : ∀ c ∈ I_self, (T c).card = q + 1 := fun c hc => by
      have hn1 : c ∉ I_low := Finset.disjoint_right.mp hdisj_ls hc
      have hn2 : c ∉ I_high := Finset.disjoint_right.mp hdisj_hs hc
      simp [T, hn1, hn2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
    have hcard : I_self.card ≤ 2 := by
      calc I_self.card
          ≤ (if r % 2 = 0 then ({r / 2} : Finset ℕ) else ∅).card +
            (if (a + r) % 2 = 0 then ({(a + r) / 2} : Finset ℕ) else ∅).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by split_ifs <;> simp
        _ = 2 := rfl
    exact Nat.pow_le_pow_right (by omega) hcard
  rw [hp1, hp2] at hprod
  exact le_trans hprod (Nat.mul_le_mul_left _ hp3)

private def validBlock1 : Finset (Fin 8 → Bool) :=
  Finset.univ.filter fun v =>
    !v 1 && !v 2 && !v 3 && !v 4 && !v 5 && !v 6 && !v 7

private def validBlock4 : Finset (Fin 8 → Bool) :=
  Finset.univ.filter fun v =>
    !(v 0 && v 1) && (!v 0 || v 2) && (!v 1 || v 3) &&
    !v 4 && !v 5 && !v 6 && !v 7

private def validBlock4No0 : Finset (Fin 8 → Bool) :=
  Finset.univ.filter fun v =>
    !v 0 && (!v 1 || v 3) &&
    !v 4 && !v 5 && !v 6 && !v 7

private def validBlock8 : Finset (Fin 8 → Bool) :=
  Finset.univ.filter fun v =>
    !(v 0 && v 1) && (!v 0 || v 2) && (!v 1 || v 3) &&
    !(v 4 && v 5) && (!v 4 || v 6) && (!v 5 || v 7) &&
    (!v 0 || v 6) && (!v 5 || v 3)

private lemma validBlock1_card : validBlock1.card = 2 := by decide
private lemma validBlock4_card : validBlock4.card = 8 := by decide
private lemma validBlock4No0_card : validBlock4No0.card = 6 := by decide
private lemma validBlock8_card : validBlock8.card = 53 := by decide

private def enc1 (b : Bool) : Fin 8 → Bool :=
  ![b, false, false, false, false, false, false, false]

private def enc4 (b0 b1 b2 b3 : Bool) : Fin 8 → Bool :=
  ![b0, b1, b2, b3, false, false, false, false]

private def enc8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool :=
  ![b0, b1, b2, b3, b4, b5, b6, b7]

private lemma validMin_q2_empty_card {g a : ℕ} (ha : a ∈ Finset.Ioo 0 g)
    (hq2 : g / a = 2) (hr0 : 0 < g % a) :
    let r := g % a
    ((validMin g a).filter fun A => ∀ c ∈ Finset.Ioo 0 r, a + c ∉ A).card ≤ 2 ^ (a - 2) := by
  intro r
  have hbounds := Finset.mem_Ioo.mp ha
  have hr_lt : r < a := Nat.mod_lt g hbounds.1
  have hg : g = 2 * a + r := by
    have := Nat.div_add_mod g a
    rw [hq2] at this
    change a * 2 + r = g at this
    linarith
  let U : Finset ℕ := Finset.Ioo (a + r) (2 * a) ∪ Finset.Ioo (2 * a) g
  have hU_card : U.card ≤ a - 2 := by
    calc U.card
        ≤ (Finset.Ioo (a + r) (2 * a)).card + (Finset.Ioo (2 * a) g).card := Finset.card_union_le _ _
      _ = (2 * a - (a + r) - 1) + (g - 2 * a - 1) := by simp [Nat.card_Ioo]
      _ = a - 2 := by omega
  have hle : ((validMin g a).filter fun A => ∀ c ∈ Finset.Ioo 0 r, a + c ∉ A).card ≤
      ∏ _x ∈ U, (Finset.univ : Finset Bool).card := by
    apply card_le_prod_of_injOn (F := fun A x => decide (x ∈ A))
    · intro _ _ _ _; exact Finset.mem_univ _
    · intro A hA B hB heq
      rw [Finset.mem_filter] at hA hB
      ext x
      by_cases hx : x ∈ Finset.Ioo 0 g
      · have hxb := Finset.mem_Ioo.mp hx
        by_cases h1 : x < a
        · rw [validMin, Finset.mem_filter] at hA hB
          exact iff_of_false (fun h => by linarith [hA.1.2.2 x h]) (fun h => by linarith [hB.1.2.2 x h])
        · by_cases h2 : x = a
          · rw [validMin, Finset.mem_filter] at hA hB
            rw [h2]; exact iff_of_true hA.1.2.1 hB.1.2.1
          · by_cases h3 : x < a + r
            · have hc : x - a ∈ Finset.Ioo 0 r := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
              have hax : a + (x - a) = x := by omega
              exact iff_of_false (hax ▸ hA.2 (x - a) hc) (hax ▸ hB.2 (x - a) hc)
            · by_cases h4 : x = a + r
              · have hmod : x % a = g % a := by
                  rw [h4, Nat.add_mod_left]
                  exact Nat.mod_eq_of_lt hr_lt
                exact iff_of_false (validMin_mod_r_notMem hA.1 hbounds.1 hmod)
                                   (validMin_mod_r_notMem hB.1 hbounds.1 hmod)
              · by_cases h5 : x = 2 * a
                · have hmA := validMin_mul_mem hA.1 2 (by omega) (by omega)
                  have hmB := validMin_mul_mem hB.1 2 (by omega) (by omega)
                  rw [h5]; exact iff_of_true hmA hmB
                · have hxU : x ∈ U := by
                    simp only [U, Finset.mem_union, Finset.mem_Ioo]
                    omega
                  have := heq x hxU
                  simpa using this
      · rw [validMin, Finset.mem_filter] at hA hB
        have h1 := (mem_validSet.mp hA.1.1).1
        have h2 := (mem_validSet.mp hB.1.1).1
        exact iff_of_false (fun h => hx (h1 h)) (fun h => hx (h2 h))
  simp only [Fintype.card_bool, Finset.card_univ, Finset.prod_const] at hle
  exact le_trans hle (Nat.pow_le_pow_right (by omega) hU_card)

private lemma enc4_mem_validBlock4 {g a r c : ℕ} {A : Finset ℕ}
    (hA : A ∈ validMin g a) (hg : g = 2 * a + r) (hc1 : 1 ≤ c) (hc2 : c < r - c) :
    enc4 (decide (a + c ∈ A)) (decide (a + (r - c) ∈ A))
         (decide (2 * a + c ∈ A)) (decide (2 * a + (r - c) ∈ A)) ∈ validBlock4 := by
  have h1 : ¬(a + c ∈ A ∧ a + (r - c) ∈ A) := by
    rintro ⟨h1, h2⟩
    rw [validMin, Finset.mem_filter] at hA
    exact (mem_validSet.mp hA.1).2.2 _ h1 _ h2 (by omega)
  have h2 : a + c ∈ A → 2 * a + c ∈ A := fun h => by
    have : (a + c) + a = 2 * a + c := by omega
    rw [← this]
    exact validMin_add_a_mem hA h (by omega)
  have h3 : a + (r - c) ∈ A → 2 * a + (r - c) ∈ A := fun h => by
    have : (a + (r - c)) + a = 2 * a + (r - c) := by omega
    rw [← this]
    exact validMin_add_a_mem hA h (by omega)
  rw [validBlock4, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [enc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases ha1 : a + c ∈ A <;> by_cases ha2 : a + (r - c) ∈ A <;>
    by_cases ha3 : 2 * a + c ∈ A <;> by_cases ha4 : 2 * a + (r - c) ∈ A <;>
    simp_all

private lemma enc4_mem_validBlock4No0 {g a r c : ℕ} {A : Finset ℕ}
    (hA : A ∈ validMin g a) (hg : g = 2 * a + r) (hc1 : 1 ≤ c) (hc2 : c < r - c) (hno : a + c ∉ A) :
    enc4 (decide (a + c ∈ A)) (decide (a + (r - c) ∈ A))
         (decide (2 * a + c ∈ A)) (decide (2 * a + (r - c) ∈ A)) ∈ validBlock4No0 := by
  have h3 : a + (r - c) ∈ A → 2 * a + (r - c) ∈ A := fun h => by
    have : (a + (r - c)) + a = 2 * a + (r - c) := by omega
    rw [← this]
    exact validMin_add_a_mem hA h (by omega)
  rw [validBlock4No0, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [enc4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases ha2 : a + (r - c) ∈ A <;> by_cases ha4 : 2 * a + (r - c) ∈ A <;> simp_all

private lemma enc8_mem_validBlock8_bool {b0 b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h01 : (!(b0 && b1)) = true) (h02 : (!b0 || b2) = true) (h13 : (!b1 || b3) = true)
    (h45 : (!(b4 && b5)) = true) (h46 : (!b4 || b6) = true) (h57 : (!b5 || b7) = true)
    (h06 : (!b0 || b6) = true) (h53 : (!b5 || b3) = true) :
    enc8 b0 b1 b2 b3 b4 b5 b6 b7 ∈ validBlock8 := by
  rw [validBlock8, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have e0 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 0 = b0 := rfl
  have e1 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 1 = b1 := rfl
  have e2 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 2 = b2 := rfl
  have e3 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 3 = b3 := rfl
  have e4 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 4 = b4 := rfl
  have e5 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 5 = b5 := rfl
  have e6 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 6 = b6 := rfl
  have e7 : enc8 b0 b1 b2 b3 b4 b5 b6 b7 7 = b7 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7, h01, h02, h13, h45, h46, h57, h06, h53]
  rfl

private lemma enc8_mem_validBlock8 {g a r s c : ℕ} {A : Finset ℕ}
    (hA : A ∈ validMin g a) (hs : a + s ∈ A) (hg : g = 2 * a + r)
    (hc1 : 1 ≤ c) (hcs : c + s < r - (c + s)) :
    enc8 (decide (a + c ∈ A)) (decide (a + (r - c) ∈ A))
         (decide (2 * a + c ∈ A)) (decide (2 * a + (r - c) ∈ A))
         (decide (a + (c + s) ∈ A)) (decide (a + (r - (c + s)) ∈ A))
         (decide (2 * a + (c + s) ∈ A)) (decide (2 * a + (r - (c + s)) ∈ A)) ∈ validBlock8 := by
  have h01 : ¬(a + c ∈ A ∧ a + (r - c) ∈ A) := by
    rintro ⟨h1, h2⟩
    rw [validMin, Finset.mem_filter] at hA
    exact (mem_validSet.mp hA.1).2.2 _ h1 _ h2 (by omega)
  have h02 : a + c ∈ A → 2 * a + c ∈ A := fun h => by
    have : (a + c) + a = 2 * a + c := by omega
    rw [← this]; exact validMin_add_a_mem hA h (by omega)
  have h13 : a + (r - c) ∈ A → 2 * a + (r - c) ∈ A := fun h => by
    have : (a + (r - c)) + a = 2 * a + (r - c) := by omega
    rw [← this]; exact validMin_add_a_mem hA h (by omega)
  have h45 : ¬(a + (c + s) ∈ A ∧ a + (r - (c + s)) ∈ A) := by
    rintro ⟨h1, h2⟩
    rw [validMin, Finset.mem_filter] at hA
    exact (mem_validSet.mp hA.1).2.2 _ h1 _ h2 (by omega)
  have h46 : a + (c + s) ∈ A → 2 * a + (c + s) ∈ A := fun h => by
    have : (a + (c + s)) + a = 2 * a + (c + s) := by omega
    rw [← this]; exact validMin_add_a_mem hA h (by omega)
  have h57 : a + (r - (c + s)) ∈ A → 2 * a + (r - (c + s)) ∈ A := fun h => by
    have : (a + (r - (c + s))) + a = 2 * a + (r - (c + s)) := by omega
    rw [← this]; exact validMin_add_a_mem hA h (by omega)
  have h06 : a + c ∈ A → 2 * a + (c + s) ∈ A := fun h => by
    rw [validMin, Finset.mem_filter] at hA
    have : (a + c) + (a + s) = 2 * a + (c + s) := by omega
    rw [← this]; exact (mem_validSet.mp hA.1).2.1 _ h _ hs (by omega)
  have h53 : a + (r - (c + s)) ∈ A → 2 * a + (r - c) ∈ A := fun h => by
    rw [validMin, Finset.mem_filter] at hA
    have : (a + (r - (c + s))) + (a + s) = 2 * a + (r - c) := by omega
    rw [← this]; exact (mem_validSet.mp hA.1).2.1 _ h _ hs (by omega)
  apply enc8_mem_validBlock8_bool
  · by_cases h : a + c ∈ A <;> by_cases h' : a + (r - c) ∈ A <;> simp_all
  · by_cases h : a + c ∈ A <;> simp_all
  · by_cases h : a + (r - c) ∈ A <;> simp_all
  · by_cases h : a + (c + s) ∈ A <;> by_cases h' : a + (r - (c + s)) ∈ A <;> simp_all
  · by_cases h : a + (c + s) ∈ A <;> simp_all
  · by_cases h : a + (r - (c + s)) ∈ A <;> simp_all
  · by_cases h : a + c ∈ A <;> simp_all
  · by_cases h : a + (r - (c + s)) ∈ A <;> simp_all

private lemma validMin_q2_s_ge_card {g a s : ℕ} (ha : a ∈ Finset.Ioo 0 g)
    (hq2 : g / a = 2) (hr0 : 0 < g % a) (hs : s ∈ Finset.Ioo 0 (g % a)) :
    let r := g % a
    let m := (r - 1) / 2
    let k := min (s - 1) m
    ((validMin g a).filter fun A => a + s ∈ A ∧ ∀ c ∈ Finset.Ioo 0 s, a + c ∉ A).card ≤
      2 * 2 ^ (a - r - 1) * 6 ^ k * 8 ^ (m - k) := by
  intro r m k
  have hbounds := Finset.mem_Ioo.mp ha
  have hr_lt : r < a := Nat.mod_lt g hbounds.1
  have hsb := Finset.mem_Ioo.mp hs
  have hg : g = 2 * a + r := by
    have := Nat.div_add_mod g a
    rw [hq2] at this
    change a * 2 + r = g at this
    linarith
  let S_s := (validMin g a).filter fun A => a + s ∈ A ∧ ∀ c ∈ Finset.Ioo 0 s, a + c ∉ A
  let I_mid : Finset ℕ := Finset.Ioo (a + r) (2 * a)
  let I_cen : Finset ℕ := if r % 2 = 0 then {2 * a + r / 2} else ∅
  let I_p1 : Finset ℕ := (Finset.Icc 1 k).image (fun c => g + c)
  let I_p2 : Finset ℕ := (Finset.Icc (k + 1) m).image (fun c => g + c)
  let I : Finset ℕ := I_mid ∪ I_cen ∪ I_p1 ∪ I_p2
  let F : Finset ℕ → ℕ → (Fin 8 → Bool) := fun A i =>
    if i < g then enc1 (decide (i ∈ A))
    else
      let c := i - g
      enc4 (decide (a + c ∈ A)) (decide (a + (r - c) ∈ A))
           (decide (2 * a + c ∈ A)) (decide (2 * a + (r - c) ∈ A))
  let T : ℕ → Finset (Fin 8 → Bool) := fun i =>
    if i < g then validBlock1
    else if i ∈ I_p1 then validBlock4No0
    else validBlock4
  have hmem : ∀ A ∈ S_s, ∀ i ∈ I, F A i ∈ T i := by
    intro A hA i hi
    rw [Finset.mem_filter] at hA
    dsimp only [F, T]
    by_cases hlt : i < g
    · simp only [hlt, ↓reduceIte, validBlock1, Finset.mem_filter, Finset.mem_univ, true_and,
        enc1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      decide
    · simp only [hlt, ↓reduceIte]
      by_cases hp1 : i ∈ I_p1
      · simp only [hp1, ↓reduceIte]
        rw [Finset.mem_image] at hp1
        rcases hp1 with ⟨c, hc, rfl⟩
        rw [Finset.mem_Icc] at hc
        have hsub : g + c - g = c := by omega
        rw [hsub]
        exact enc4_mem_validBlock4No0 hA.1 hg hc.1 (by omega)
          (hA.2.2 c (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))
      · simp only [hp1, ↓reduceIte]
        have hp2 : i ∈ I_p2 := by
          simp only [I, I_mid, I_cen, Finset.mem_union, Finset.mem_Ioo] at hi
          rcases hi with (((h1 | h2) | h3) | h4)
          · omega
          · split_ifs at h2 with hev
            · rw [Finset.mem_singleton] at h2; omega
            · exact False.elim (Finset.notMem_empty i h2)
          · exact False.elim (hp1 h3)
          · exact h4
        rw [Finset.mem_image] at hp2
        rcases hp2 with ⟨c, hc, rfl⟩
        rw [Finset.mem_Icc] at hc
        have hsub : g + c - g = c := by omega
        rw [hsub]
        exact enc4_mem_validBlock4 hA.1 hg (by omega) (by omega)
  have hinj : ∀ A ∈ S_s, ∀ B ∈ S_s, (∀ i ∈ I, F A i = F B i) → A = B := by
    intro A hA B hB heq
    rw [Finset.mem_filter] at hA hB
    ext x
    by_cases hx : x ∈ Finset.Ioo 0 g
    · have hxb := Finset.mem_Ioo.mp hx
      by_cases h1 : x < a
      · rw [validMin, Finset.mem_filter] at hA hB
        exact iff_of_false (fun h => by linarith [hA.1.2.2 x h]) (fun h => by linarith [hB.1.2.2 x h])
      · by_cases h2 : x = a
        · rw [validMin, Finset.mem_filter] at hA hB
          rw [h2]; exact iff_of_true hA.1.2.1 hB.1.2.1
        · by_cases h3 : x < a + r
          · let c := x - a
            by_cases hcm : c ≤ m
            · have hiI : g + c ∈ I := by
                simp only [I, I_p1, I_p2, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
                by_cases hck : c ≤ k
                · exact Or.inl (Or.inr ⟨c, ⟨by omega, hck⟩, rfl⟩)
                · exact Or.inr ⟨c, ⟨by omega, hcm⟩, rfl⟩
              have hF := congrFun (heq (g + c) hiI) 0
              have hnotlt : ¬(g + c < g) := by omega
              simp only [F, hnotlt, ↓reduceIte, enc4, Matrix.cons_val_zero] at hF
              have hsub : g + c - g = c := by omega
              have hax : a + c = x := by omega
              rw [hsub, hax] at hF
              simpa using hF
            · by_cases hmid : 2 * c = r
              · have hnotA : x ∉ A := fun h => by
                  rw [validMin, Finset.mem_filter] at hA
                  exact (mem_validSet.mp hA.1.1).2.2 x h x h (by omega)
                have hnotB : x ∉ B := fun h => by
                  rw [validMin, Finset.mem_filter] at hB
                  exact (mem_validSet.mp hB.1.1).2.2 x h x h (by omega)
                exact iff_of_false hnotA hnotB
              · let d := r - c
                have hiI : g + d ∈ I := by
                  simp only [I, I_p1, I_p2, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
                  by_cases hdk : d ≤ k
                  · exact Or.inl (Or.inr ⟨d, ⟨by omega, hdk⟩, rfl⟩)
                  · exact Or.inr ⟨d, ⟨by omega, by omega⟩, rfl⟩
                have hF := congrFun (heq (g + d) hiI) 1
                have hnotlt : ¬(g + d < g) := by omega
                simp only [F, hnotlt, ↓reduceIte, enc4, Matrix.cons_val_one] at hF
                have hsub : g + d - g = d := by omega
                have hax : a + (r - d) = x := by omega
                rw [hsub, hax] at hF
                simpa using hF
          · by_cases h4 : x = a + r
            · have hmod : x % a = g % a := by
                rw [h4, Nat.add_mod_left]
                exact Nat.mod_eq_of_lt hr_lt
              exact iff_of_false (validMin_mod_r_notMem hA.1 hbounds.1 hmod)
                                 (validMin_mod_r_notMem hB.1 hbounds.1 hmod)
            · by_cases h5 : x < 2 * a
              · have hxI : x ∈ I := by
                  simp only [I, I_mid, Finset.mem_union, Finset.mem_Ioo]
                  exact Or.inl (Or.inl (Or.inl ⟨by omega, h5⟩))
                have hF := congrFun (heq x hxI) 0
                simp only [F, hxb.2, ↓reduceIte, enc1, Matrix.cons_val_zero] at hF
                simpa using hF
              · by_cases h6 : x = 2 * a
                · have hmA := validMin_mul_mem hA.1 2 (by omega) (by omega)
                  have hmB := validMin_mul_mem hB.1 2 (by omega) (by omega)
                  rw [h6]; exact iff_of_true hmA hmB
                · let c := x - 2 * a
                  by_cases hcm : c ≤ m
                  · have hiI : g + c ∈ I := by
                      simp only [I, I_p1, I_p2, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
                      by_cases hck : c ≤ k
                      · exact Or.inl (Or.inr ⟨c, ⟨by omega, hck⟩, rfl⟩)
                      · exact Or.inr ⟨c, ⟨by omega, hcm⟩, rfl⟩
                    have hF := congrFun (heq (g + c) hiI) 2
                    have hnotlt : ¬(g + c < g) := by omega
                    simp only [F, hnotlt, ↓reduceIte, enc4, Matrix.cons_val] at hF
                    have hsub : g + c - g = c := by omega
                    have hax : 2 * a + c = x := by omega
                    rw [hsub, hax] at hF
                    simpa using hF
                  · by_cases hmid : 2 * c = r
                    · have hrev : r % 2 = 0 := by omega
                      have hxI : x ∈ I := by
                        simp only [I, I_cen, hrev, ↓reduceIte, Finset.mem_union, Finset.mem_singleton]
                        exact Or.inl (Or.inl (Or.inr (by omega)))
                      have hF := congrFun (heq x hxI) 0
                      simp only [F, hxb.2, ↓reduceIte, enc1, Matrix.cons_val_zero] at hF
                      simpa using hF
                    · let d := r - c
                      have hiI : g + d ∈ I := by
                        simp only [I, I_p1, I_p2, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
                        by_cases hdk : d ≤ k
                        · exact Or.inl (Or.inr ⟨d, ⟨by omega, hdk⟩, rfl⟩)
                        · exact Or.inr ⟨d, ⟨by omega, by omega⟩, rfl⟩
                      have hF := congrFun (heq (g + d) hiI) 3
                      have hnotlt : ¬(g + d < g) := by omega
                      simp only [F, hnotlt, ↓reduceIte, enc4, Matrix.cons_val] at hF
                      have hsub : g + d - g = d := by omega
                      have hax : 2 * a + (r - d) = x := by omega
                      rw [hsub, hax] at hF
                      simpa using hF
    · rw [validMin, Finset.mem_filter] at hA hB
      have h1 := (mem_validSet.mp hA.1.1).1
      have h2 := (mem_validSet.mp hB.1.1).1
      exact iff_of_false (fun h => hx (h1 h)) (fun h => hx (h2 h))
  have hprod := card_le_prod_of_injOn hmem hinj
  have hd1 : Disjoint I_mid I_cen := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [I_mid, I_cen, Finset.mem_Ioo] at h1 h2
    split_ifs at h2 <;> simp_all
  have hd2 : Disjoint (I_mid ∪ I_cen) I_p1 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [I_mid, I_cen, I_p1, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨c, hc, rfl⟩
    rcases h1 with h1 | h1
    · omega
    · split_ifs at h1 <;> (simp_all; try omega)
  have hd3 : Disjoint (I_mid ∪ I_cen ∪ I_p1) I_p2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [I_mid, I_cen, I_p1, I_p2, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image, Finset.mem_Icc] at h1 h2
    rcases h2 with ⟨c, hc, rfl⟩
    rcases h1 with ((h1 | h1) | ⟨c', hc', heqc⟩)
    · omega
    · split_ifs at h1 <;> (simp_all; try omega)
    · omega
  have hpeq : ∏ i ∈ I, (T i).card =
      (∏ i ∈ I_mid, (T i).card) * (∏ i ∈ I_cen, (T i).card) *
      (∏ i ∈ I_p1, (T i).card) * (∏ i ∈ I_p2, (T i).card) := by
    simp only [I, Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
  rw [hpeq] at hprod
  have hp_mid : ∏ i ∈ I_mid, (T i).card = 2 ^ (a - r - 1) := by
    have : ∀ i ∈ I_mid, (T i).card = 2 := fun i hi => by
      have h1 := Finset.mem_Ioo.mp hi
      have hlt : i < g := by omega
      simp [T, hlt, validBlock1_card]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    simp only [I_mid, Nat.card_Ioo]
    congr 1; omega
  have hp_cen : ∏ i ∈ I_cen, (T i).card ≤ 2 := by
    have : ∀ i ∈ I_cen, (T i).card = 2 := fun i hi => by
      dsimp only [I_cen] at hi
      split_ifs at hi with hev
      · rw [Finset.mem_singleton] at hi
        have hlt : i < g := by omega
        simp [T, hlt, validBlock1_card]
      · exact False.elim (Finset.notMem_empty i hi)
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    dsimp only [I_cen]
    split_ifs <;> simp
  have hp_p1 : ∏ i ∈ I_p1, (T i).card = 6 ^ k := by
    have : ∀ i ∈ I_p1, (T i).card = 6 := fun i hi => by
      have hnotlt : ¬(i < g) := by
        rw [Finset.mem_image] at hi
        rcases hi with ⟨c, hc, rfl⟩
        omega
      simp [T, hnotlt, hi, validBlock4No0_card]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hinj_add : Function.Injective (fun c => g + c) := add_right_injective g
    rw [Finset.card_image_of_injective _ hinj_add, Nat.card_Icc]
    congr 1
  have hp_p2 : ∏ i ∈ I_p2, (T i).card = 8 ^ (m - k) := by
    have : ∀ i ∈ I_p2, (T i).card = 8 := fun i hi => by
      have hnotlt : ¬(i < g) := by
        rw [Finset.mem_image] at hi
        rcases hi with ⟨c, hc, rfl⟩
        omega
      have hnotp1 : i ∉ I_p1 := by
        intro h1
        exact Finset.disjoint_right.mp hd3 hi (Finset.mem_union_right _ h1)
      simp [T, hnotlt, hnotp1, validBlock4_card]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    have hinj_add : Function.Injective (fun c => g + c) := add_right_injective g
    rw [Finset.card_image_of_injective _ hinj_add, Nat.card_Icc]
    congr 1; try omega
  rw [hp_mid, hp_p1, hp_p2] at hprod
  calc S_s.card
      ≤ 2 ^ (a - r - 1) * (∏ i ∈ I_cen, (T i).card) * 6 ^ k * 8 ^ (m - k) := hprod
    _ ≤ 2 ^ (a - r - 1) * 2 * 6 ^ k * 8 ^ (m - k) := by
        have := Nat.mul_le_mul_left (2 ^ (a - r - 1)) hp_cen
        have := Nat.mul_le_mul_right (6 ^ k) this
        exact Nat.mul_le_mul_right (8 ^ (m - k)) this
    _ = 2 * 2 ^ (a - r - 1) * 6 ^ k * 8 ^ (m - k) := by ring

private lemma P8_card_ge {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    m - s ≤ 2 * ((Finset.Icc 1 (m - s)).filter fun c => ((c - 1) / s) % 2 = 0).card := by
  let P8 := (Finset.Icc 1 (m - s)).filter fun c => ((c - 1) / s) % 2 = 0
  let Q8 := (Finset.Icc 1 (m - s)).filter fun c => ((c - 1) / s) % 2 ≠ 0
  have hdisj : Disjoint P8 Q8 := by
    rw [Finset.disjoint_left]; intro c h1 h2
    rw [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hunion : P8 ∪ Q8 = Finset.Icc 1 (m - s) := by
    ext c; simp only [P8, Q8, Finset.mem_union, Finset.mem_filter]
    by_cases h : ((c - 1) / s) % 2 = 0 <;> simp [h]
  have hsum : P8.card + Q8.card = (Finset.Icc 1 (m - s)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard : (Finset.Icc 1 (m - s)).card = m - s := by
    rw [Nat.card_Icc]; omega
  have hQle : Q8.card ≤ P8.card := by
    have hinj : Set.InjOn (fun c => c - s) (Q8 : Set ℕ) := by
      intro c1 hc1 c2 hc2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hc1 hc2
      have h1 : (c1 - 1) / s ≠ 0 := fun h => hc1.2 (by rw [h])
      have h2 : (c2 - 1) / s ≠ 0 := fun h => hc2.2 (by rw [h])
      have hc1s : s ≤ c1 - 1 := by
        by_contra hlt; exact h1 (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
      have hc2s : s ≤ c2 - 1 := by
        by_contra hlt; exact h2 (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
      dsimp only at heq; omega
    have hmap : Q8.image (fun c => c - s) ⊆ P8 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hc ⊢
      have hq1 : (c - 1) / s ≠ 0 := fun h => hc.2 (by rw [h])
      have hcs : s ≤ c - 1 := by
        by_contra hlt; exact hq1 (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hdiv : (c - s - 1) / s + 1 = (c - 1) / s := by
        have hsub : c - s - 1 + s = c - 1 := by omega
        rw [← Nat.add_div_right _ (by omega : 0 < s), hsub]
      omega
    calc Q8.card
        = (Q8.image (fun c => c - s)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P8.card := Finset.card_le_card hmap
  dsimp only [P8] at hsum hQle
  omega

private lemma validMin_q2_s_lt_card {g a s : ℕ} (ha : a ∈ Finset.Ioo 0 g)
    (hq2 : g / a = 2) (hr0 : 0 < g % a) (hs : s ∈ Finset.Ioo 0 (g % a)) :
    let r := g % a
    let m := (r - 1) / 2
    let P8 := (Finset.Icc 1 (m - s)).filter fun c => ((c - 1) / s) % 2 = 0
    ((validMin g a).filter fun A => a + s ∈ A ∧ ∀ c ∈ Finset.Ioo 0 s, a + c ∉ A).card ≤
      2 * 2 ^ (a - r - 1) * 53 ^ P8.card * 8 ^ (m - 2 * P8.card) := by
  intro r m P8
  have hbounds := Finset.mem_Ioo.mp ha
  have hr_lt : r < a := Nat.mod_lt g hbounds.1
  have hsb := Finset.mem_Ioo.mp hs
  have hg : g = 2 * a + r := by
    have := Nat.div_add_mod g a
    rw [hq2] at this
    change a * 2 + r = g at this
    linarith
  let S_s := (validMin g a).filter fun A => a + s ∈ A ∧ ∀ c ∈ Finset.Ioo 0 s, a + c ∉ A
  let P8_shift : Finset ℕ := P8.image (fun c => c + s)
  have hP8_sub : P8 ⊆ Finset.Icc 1 m := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    exact Finset.mem_Icc.mpr ⟨hc.1.1, by omega⟩
  have hP8s_sub : P8_shift ⊆ Finset.Icc 1 m := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hP8_disj : Disjoint P8 P8_shift := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_filter, Finset.mem_Icc] at hy1
    rcases Finset.mem_image.mp hy2 with ⟨c, hc, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    have hdiv : (c + s - 1) / s = (c - 1) / s + 1 := by
      have hsub : c + s - 1 = c - 1 + s := by omega
      rw [hsub, Nat.add_div_right _ hsb.1]
    omega
  have hU_sub : P8 ∪ P8_shift ⊆ Finset.Icc 1 m := Finset.union_subset hP8_sub hP8s_sub
  have hU_card : (P8 ∪ P8_shift).card = 2 * P8.card := by
    rw [Finset.card_union_of_disjoint hP8_disj]
    have hinj : Function.Injective (fun c => c + s) := add_left_injective s
    rw [Finset.card_image_of_injective _ hinj]
    omega
  let R4 : Finset ℕ := (Finset.Icc 1 m) \ (P8 ∪ P8_shift)
  have hR4_card : R4.card = m - 2 * P8.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub, hU_card, Nat.card_Icc]
    omega
  let I_mid : Finset ℕ := Finset.Ioo (a + r) (2 * a)
  let I_cen : Finset ℕ := if r % 2 = 0 then {2 * a + r / 2} else ∅
  let I_8 : Finset ℕ := P8.image (fun c => g + c)
  let I_4 : Finset ℕ := R4.image (fun c => g + c)
  let I : Finset ℕ := I_mid ∪ I_cen ∪ I_8 ∪ I_4
  let F : Finset ℕ → ℕ → (Fin 8 → Bool) := fun A i =>
    if i < g then enc1 (decide (i ∈ A))
    else if i ∈ I_8 then
      let c := i - g
      enc8 (decide (a + c ∈ A)) (decide (a + (r - c) ∈ A))
           (decide (2 * a + c ∈ A)) (decide (2 * a + (r - c) ∈ A))
           (decide (a + (c + s) ∈ A)) (decide (a + (r - (c + s)) ∈ A))
           (decide (2 * a + (c + s) ∈ A)) (decide (2 * a + (r - (c + s)) ∈ A))
    else
      let c := i - g
      enc4 (decide (a + c ∈ A)) (decide (a + (r - c) ∈ A))
           (decide (2 * a + c ∈ A)) (decide (2 * a + (r - c) ∈ A))
  let T : ℕ → Finset (Fin 8 → Bool) := fun i =>
    if i < g then validBlock1
    else if i ∈ I_8 then validBlock8
    else validBlock4
  have hmem : ∀ A ∈ S_s, ∀ i ∈ I, F A i ∈ T i := by
    intro A hA i hi
    rw [Finset.mem_filter] at hA
    dsimp only [F, T]
    by_cases hlt : i < g
    · simp only [hlt, ↓reduceIte, validBlock1, Finset.mem_filter, Finset.mem_univ, true_and,
        enc1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      decide
    · simp only [hlt, ↓reduceIte]
      by_cases h8 : i ∈ I_8
      · simp only [h8, ↓reduceIte]
        rcases Finset.mem_image.mp h8 with ⟨c, hc, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Icc] at hc
        have hsub : g + c - g = c := by omega
        rw [hsub]
        exact enc8_mem_validBlock8 hA.1 hA.2.1 hg hc.1.1 (by omega)
      · simp only [h8, ↓reduceIte]
        have h4 : i ∈ I_4 := by
          simp only [I, I_mid, I_cen, Finset.mem_union, Finset.mem_Ioo] at hi
          rcases hi with (((h1 | h2) | h3) | h4)
          · omega
          · split_ifs at h2 with hev
            · rw [Finset.mem_singleton] at h2; omega
            · exact False.elim (Finset.notMem_empty i h2)
          · exact False.elim (h8 h3)
          · exact h4
        rcases Finset.mem_image.mp h4 with ⟨c, hc, rfl⟩
        have hcIcc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hc).1
        have hsub : g + c - g = c := by omega
        rw [hsub]
        exact enc4_mem_validBlock4 hA.1 hg hcIcc.1 (by omega)
  have hinj : ∀ A ∈ S_s, ∀ B ∈ S_s, (∀ i ∈ I, F A i = F B i) → A = B := by
    intro A hA B hB heq
    rw [Finset.mem_filter] at hA hB
    have h_elem : ∀ c ∈ Finset.Icc 1 m,
        (a + c ∈ A ↔ a + c ∈ B) ∧
        (a + (r - c) ∈ A ↔ a + (r - c) ∈ B) ∧
        (2 * a + c ∈ A ↔ 2 * a + c ∈ B) ∧
        (2 * a + (r - c) ∈ A ↔ 2 * a + (r - c) ∈ B) := by
      intro c hc
      by_cases hP : c ∈ P8
      · have hiI : g + c ∈ I :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP))
        have hi8 : g + c ∈ I_8 := Finset.mem_image_of_mem _ hP
        have hnotlt : ¬(g + c < g) := by omega
        have hsub : g + c - g = c := by omega
        have hF := heq (g + c) hiI
        simp only [F, hnotlt, hi8, ↓reduceIte, hsub] at hF
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h0 := congrFun hF 0; change decide (a + c ∈ A) = decide (a + c ∈ B) at h0; simpa using h0
        · have h1 := congrFun hF 1; change decide (a + (r - c) ∈ A) = decide (a + (r - c) ∈ B) at h1; simpa using h1
        · have h2 := congrFun hF 2; change decide (2 * a + c ∈ A) = decide (2 * a + c ∈ B) at h2; simpa using h2
        · have h3 := congrFun hF 3; change decide (2 * a + (r - c) ∈ A) = decide (2 * a + (r - c) ∈ B) at h3; simpa using h3
      · by_cases hPs : c ∈ P8_shift
        · rcases Finset.mem_image.mp hPs with ⟨c', hc', rfl⟩
          have hiI : g + c' ∈ I :=
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc'))
          have hi8 : g + c' ∈ I_8 := Finset.mem_image_of_mem _ hc'
          have hnotlt : ¬(g + c' < g) := by omega
          have hsub : g + c' - g = c' := by omega
          have hF := heq (g + c') hiI
          simp only [F, hnotlt, hi8, ↓reduceIte, hsub] at hF
          refine ⟨?_, ?_, ?_, ?_⟩
          · have h4 := congrFun hF 4; change decide (a + (c' + s) ∈ A) = decide (a + (c' + s) ∈ B) at h4; simpa using h4
          · have h5 := congrFun hF 5; change decide (a + (r - (c' + s)) ∈ A) = decide (a + (r - (c' + s)) ∈ B) at h5; simpa using h5
          · have h6 := congrFun hF 6; change decide (2 * a + (c' + s) ∈ A) = decide (2 * a + (c' + s) ∈ B) at h6; simpa using h6
          · have h7 := congrFun hF 7; change decide (2 * a + (r - (c' + s)) ∈ A) = decide (2 * a + (r - (c' + s)) ∈ B) at h7; simpa using h7
        · have hR : c ∈ R4 := Finset.mem_sdiff.mpr ⟨hc, by simp [hP, hPs]⟩
          have hiI : g + c ∈ I := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hR)
          have hi8 : g + c ∉ I_8 := by
            intro h8
            rcases Finset.mem_image.mp h8 with ⟨c', hc', heqc⟩
            have : c' = c := by omega
            subst this; exact hP hc'
          have hnotlt : ¬(g + c < g) := by omega
          have hsub : g + c - g = c := by omega
          have hF := heq (g + c) hiI
          simp only [F, hnotlt, hi8, ↓reduceIte, hsub] at hF
          refine ⟨?_, ?_, ?_, ?_⟩
          · have h0 := congrFun hF 0; change decide (a + c ∈ A) = decide (a + c ∈ B) at h0; simpa using h0
          · have h1 := congrFun hF 1; change decide (a + (r - c) ∈ A) = decide (a + (r - c) ∈ B) at h1; simpa using h1
          · have h2 := congrFun hF 2; change decide (2 * a + c ∈ A) = decide (2 * a + c ∈ B) at h2; simpa using h2
          · have h3 := congrFun hF 3; change decide (2 * a + (r - c) ∈ A) = decide (2 * a + (r - c) ∈ B) at h3; simpa using h3
    ext x
    by_cases hx : x ∈ Finset.Ioo 0 g
    · have hxb := Finset.mem_Ioo.mp hx
      by_cases h1 : x < a
      · rw [validMin, Finset.mem_filter] at hA hB
        exact iff_of_false (fun h => by linarith [hA.1.2.2 x h]) (fun h => by linarith [hB.1.2.2 x h])
      · by_cases h2 : x = a
        · rw [validMin, Finset.mem_filter] at hA hB
          rw [h2]; exact iff_of_true hA.1.2.1 hB.1.2.1
        · by_cases h3 : x < a + r
          · let c := x - a
            by_cases hcm : c ≤ m
            · have := (h_elem c (Finset.mem_Icc.mpr ⟨by omega, hcm⟩)).1
              rwa [show a + c = x by omega] at this
            · by_cases hmid : r % 2 = 0 ∧ c = r / 2
              · rw [validMin, Finset.mem_filter] at hA hB
                exact iff_of_false
                  (fun h => (mem_validSet.mp hA.1.1).2.2 x h x h (by omega))
                  (fun h => (mem_validSet.mp hB.1.1).2.2 x h x h (by omega))
              · have := (h_elem (r - c) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
                rwa [show a + (r - (r - c)) = x by omega] at this
          · by_cases h4 : x = a + r
            · rw [validMin, Finset.mem_filter] at hA hB
              exact iff_of_false
                (fun h => (mem_validSet.mp hA.1.1).2.2 x h a hA.1.2.1 (by omega))
                (fun h => (mem_validSet.mp hB.1.1).2.2 x h a hB.1.2.1 (by omega))
            · by_cases h5 : x < 2 * a
              · have hiI : x ∈ I := Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_Ioo.mpr ⟨by omega, h5⟩)))
                have hF := congrFun (heq x hiI) 0
                have hlt : x < g := by omega
                simp only [F, hlt, ↓reduceIte, enc1, Matrix.cons_val_zero] at hF
                simpa using hF
              · by_cases h6 : x = 2 * a
                · have hmA := validMin_mul_mem hA.1 2 (by omega) (by omega)
                  have hmB := validMin_mul_mem hB.1 2 (by omega) (by omega)
                  rw [h6]; exact iff_of_true hmA hmB
                · let c := x - 2 * a
                  by_cases hcm : c ≤ m
                  · have := (h_elem c (Finset.mem_Icc.mpr ⟨by omega, hcm⟩)).2.2.1
                    rwa [show 2 * a + c = x by omega] at this
                  · by_cases hmid : r % 2 = 0 ∧ c = r / 2
                    · have hiI : x ∈ I := by
                        refine Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_union_right _ ?_))
                        simp only [I_cen, hmid.1, ↓reduceIte, Finset.mem_singleton]
                        omega
                      have hF := congrFun (heq x hiI) 0
                      have hlt : x < g := by omega
                      simp only [F, hlt, ↓reduceIte, enc1, Matrix.cons_val_zero] at hF
                      simpa using hF
                    · have := (h_elem (r - c) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.2.2
                      rwa [show 2 * a + (r - (r - c)) = x by omega] at this
    · rw [validMin, Finset.mem_filter] at hA hB
      have h1 := (mem_validSet.mp hA.1.1).1
      have h2 := (mem_validSet.mp hB.1.1).1
      exact iff_of_false (fun h => hx (h1 h)) (fun h => hx (h2 h))
  have hprod := card_le_prod_of_injOn hmem hinj
  have hd1 : Disjoint I_mid I_cen := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [I_mid, I_cen, Finset.mem_Ioo] at h1 h2
    split_ifs at h2 <;> simp_all
  have hd2 : Disjoint (I_mid ∪ I_cen) I_8 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [I_mid, I_cen, I_8, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image] at h1 h2
    rcases h2 with ⟨c, _, rfl⟩
    rcases h1 with h1 | h1
    · omega
    · split_ifs at h1 with hev
      · rw [Finset.mem_singleton] at h1; omega
      · exact Finset.notMem_empty _ h1
  have hd3 : Disjoint (I_mid ∪ I_cen ∪ I_8) I_4 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [I_mid, I_cen, I_8, I_4, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image] at h1 h2
    rcases h2 with ⟨c, hc, rfl⟩
    rcases h1 with ((h1 | h1) | ⟨c', hc', heqc⟩)
    · omega
    · split_ifs at h1 with hev
      · rw [Finset.mem_singleton] at h1; omega
      · exact Finset.notMem_empty _ h1
    · have : c' = c := by omega
      subst this
      exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ hc')
  have hpeq : ∏ i ∈ I, (T i).card =
      (∏ i ∈ I_mid, (T i).card) * (∏ i ∈ I_cen, (T i).card) *
      (∏ i ∈ I_8, (T i).card) * (∏ i ∈ I_4, (T i).card) := by
    simp only [I, Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
  rw [hpeq] at hprod
  have hp_mid : ∏ i ∈ I_mid, (T i).card = 2 ^ (a - r - 1) := by
    have : ∀ i ∈ I_mid, (T i).card = 2 := fun i hi => by
      have h1 := Finset.mem_Ioo.mp hi
      have hlt : i < g := by omega
      simp [T, hlt, validBlock1_card]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    simp only [I_mid, Nat.card_Ioo]
    congr 1; omega
  have hp_cen : ∏ i ∈ I_cen, (T i).card ≤ 2 := by
    have : ∀ i ∈ I_cen, (T i).card = 2 := fun i hi => by
      dsimp only [I_cen] at hi
      split_ifs at hi with hev
      · rw [Finset.mem_singleton] at hi
        have hlt : i < g := by omega
        simp [T, hlt, validBlock1_card]
      · exact False.elim (Finset.notMem_empty i hi)
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    dsimp only [I_cen]
    split_ifs <;> simp
  have hp_8 : ∏ i ∈ I_8, (T i).card = 53 ^ P8.card := by
    have : ∀ i ∈ I_8, (T i).card = 53 := fun i hi => by
      have hnotlt : ¬(i < g) := by
        rcases Finset.mem_image.mp hi with ⟨c, _, rfl⟩; omega
      simp [T, hnotlt, hi, validBlock8_card]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    rw [Finset.card_image_of_injective _ (add_right_injective g)]
  have hp_4 : ∏ i ∈ I_4, (T i).card = 8 ^ (m - 2 * P8.card) := by
    have : ∀ i ∈ I_4, (T i).card = 8 := fun i hi => by
      have hnotlt : ¬(i < g) := by
        rcases Finset.mem_image.mp hi with ⟨c, _, rfl⟩; omega
      have hnot8 : i ∉ I_8 := fun h8 =>
        Finset.disjoint_right.mp hd3 hi (Finset.mem_union_right _ h8)
      simp [T, hnotlt, hnot8, validBlock4_card]
    rw [Finset.prod_congr rfl this, Finset.prod_const]
    rw [Finset.card_image_of_injective _ (add_right_injective g), hR4_card]
  rw [hp_mid, hp_8, hp_4] at hprod
  calc S_s.card
      ≤ 2 ^ (a - r - 1) * (∏ i ∈ I_cen, (T i).card) * 53 ^ P8.card * 8 ^ (m - 2 * P8.card) := hprod
    _ ≤ 2 ^ (a - r - 1) * 2 * 53 ^ P8.card * 8 ^ (m - 2 * P8.card) := by
        have := Nat.mul_le_mul_left (2 ^ (a - r - 1)) hp_cen
        have := Nat.mul_le_mul_right (53 ^ P8.card) this
        exact Nat.mul_le_mul_right (8 ^ (m - 2 * P8.card)) this
    _ = 2 * 2 ^ (a - r - 1) * 53 ^ P8.card * 8 ^ (m - 2 * P8.card) := by ring

private lemma geom_sum_le_inv {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, c ^ k ≤ (1 - c)⁻¹ := by
  rw [geom_sum_eq (ne_of_lt hc1)]
  have hpos : 0 < 1 - c := sub_pos.mpr hc1
  have hrew : (c ^ N - 1) / (c - 1) = (1 - c ^ N) / (1 - c) := by
    have h1 : c - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hc1)
    have h2 : 1 - c ≠ 0 := ne_of_gt hpos
    field_simp; ring
  rw [hrew, div_eq_mul_inv]
  have hle : 1 - c ^ N ≤ 1 := by linarith [pow_nonneg hc0 N]
  nlinarith [inv_pos.mpr hpos]

private lemma sum_Ioo_div_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {d : ℕ} (hd : 0 < d) (g : ℕ) :
    ∑ r ∈ Finset.Ioo 0 g, f ((r - 1) / d) ≤ (d : ℝ) * ∑ k ∈ Finset.range g, f k := by
  have hmaps : ∀ r ∈ Finset.Ioo 0 g, (r - 1) / d ∈ Finset.range g := fun r hr => by
    rw [Finset.mem_Ioo] at hr
    rw [Finset.mem_range]
    have : (r - 1) / d ≤ r - 1 := Nat.div_le_self _ _
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hconst : ∑ r ∈ (Finset.Ioo 0 g).filter (fun r => (r - 1) / d = k), f ((r - 1) / d) =
      (((Finset.Ioo 0 g).filter (fun r => (r - 1) / d = k)).card : ℝ) * f k := by
    rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  apply mul_le_mul_of_nonneg_right _ (hf k)
  have hsub : (Finset.Ioo 0 g).filter (fun r => (r - 1) / d = k) ⊆
      Finset.Icc (d * k + 1) (d * k + d) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Ioo] at hr
    rw [Finset.mem_Icc]
    have h1 := Nat.div_add_mod (r - 1) d
    have h2 := Nat.mod_lt (r - 1) hd
    rw [hr.2] at h1
    omega
  have hcard : ((Finset.Ioo 0 g).filter (fun r => (r - 1) / d = k)).card ≤ d := by
    calc ((Finset.Ioo 0 g).filter (fun r => (r - 1) / d = k)).card
        ≤ (Finset.Icc (d * k + 1) (d * k + d)).card := Finset.card_le_card hsub
      _ = d := by rw [Nat.card_Icc]; omega
  exact_mod_cast hcard

private lemma sum_validMin_q1 (g : ℕ) :
    ∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = 1), ((validMin g a).card : ℝ) ≤
      (Real.sqrt 2) ^ g := by
  let S := (Finset.Ioo 0 g).filter (fun a => g / a = 1)
  have h1 : ∑ a ∈ S, (validMin g a).card ≤ ∑ a ∈ S, 2 ^ (g - a - 1) :=
    Finset.sum_le_sum fun a _ => validMin_q1_card
  have hinj : Set.InjOn (fun a => g - a - 1) (S : Set ℕ) := by
    intro a1 ha1 a2 ha2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at ha1 ha2
    dsimp only at heq; omega
  have hmap : S.image (fun a => g - a - 1) ⊆ Finset.range ((g - 1) / 2) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Ioo] at ha
    rw [Finset.mem_range]
    have hdiv := Nat.div_add_mod g a
    have hmod := Nat.mod_lt g ha.1.1
    rw [ha.2] at hdiv
    omega
  have hsum_nat : ∑ a ∈ S, 2 ^ (g - a - 1) ≤ 2 ^ ((g - 1) / 2) := by
    rw [← Finset.sum_image hinj]
    calc ∑ y ∈ S.image (fun a => g - a - 1), 2 ^ y
        ≤ ∑ y ∈ Finset.range ((g - 1) / 2), 2 ^ y :=
          Finset.sum_le_sum_of_subset hmap
      _ ≤ 2 ^ ((g - 1) / 2) := by
          have h2 : ∀ k : ℕ, ∑ y ∈ Finset.range k, 2 ^ y + 1 = 2 ^ k := by
            intro k; induction k with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
          have := h2 ((g - 1) / 2); omega
  have hle_nat : ∑ a ∈ S, (validMin g a).card ≤ 2 ^ ((g - 1) / 2) := le_trans h1 hsum_nat
  have hle_real : ∑ a ∈ S, ((validMin g a).card : ℝ) ≤ (2 : ℝ) ^ ((g - 1) / 2) := by
    exact_mod_cast hle_nat
  exact le_trans hle_real (two_pow_le_sqrt2_pow (by omega))

private lemma seven_fifths_pow_ge (q : ℕ) (hq : 6 ≤ q) :
    ((q + 1 : ℕ) : ℝ) ≤ (7 / 5 : ℝ) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast at ih ⊢
    rw [pow_succ]
    have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

private lemma sum_validMin_q6 (g : ℕ) :
    ∑ a ∈ (Finset.Ioo 0 g).filter (fun a => 6 ≤ g / a), ((validMin g a).card : ℝ) ≤
      200 * (Real.sqrt 2) ^ g := by
  let S := (Finset.Ioo 0 g).filter (fun a => 6 ≤ g / a)
  have hterm : ∀ a ∈ S, ((validMin g a).card : ℝ) ≤ (7 / 5 : ℝ) ^ g := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have h1 : ((validMin g a).card : ℝ) ≤ (((g / a + 1 : ℕ) : ℝ)) ^ a := by
      exact_mod_cast validMin_card_le_pow ha.1
    have h2 : (((g / a + 1 : ℕ) : ℝ)) ^ a ≤ ((7 / 5 : ℝ) ^ (g / a)) ^ a :=
      pow_le_pow_left₀ (by positivity) (seven_fifths_pow_ge (g / a) ha.2) a
    rw [← pow_mul] at h2
    have h3 : (7 / 5 : ℝ) ^ (g / a * a) ≤ (7 / 5 : ℝ) ^ g :=
      pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact Nat.mul_div_le g a)
    exact le_trans h1 (le_trans h2 h3)
  have hsum : ∑ a ∈ S, ((validMin g a).card : ℝ) ≤ (g : ℝ) * (7 / 5 : ℝ) ^ g := by
    calc ∑ a ∈ S, ((validMin g a).card : ℝ)
        ≤ ∑ _a ∈ S, (7 / 5 : ℝ) ^ g := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (7 / 5 : ℝ) ^ g := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (g : ℝ) * (7 / 5 : ℝ) ^ g := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hsub : S ⊆ Finset.Ioo 0 g := Finset.filter_subset _ _
          have hc : S.card ≤ g := le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Ioo]; omega)
          exact_mod_cast hc
  have hbern : (g : ℝ) * (7 / 5 : ℝ) ^ g ≤ 200 * (Real.sqrt 2) ^ g := by
    have hratio : (g : ℝ) ≤ 100 * (50 / 49 : ℝ) ^ (g / 2) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 49) (g / 2)
      have h2 : (1 + 1 / 49 : ℝ) = 50 / 49 := by norm_num
      rw [h2] at h1
      have hg2 : (g : ℝ) ≤ 2 * ((g / 2 : ℕ) : ℝ) + 1 := by
        have : g ≤ 2 * (g / 2) + 1 := by omega
        exact_mod_cast this
      nlinarith
    have hpow : (50 / 49 : ℝ) ^ (g / 2) * (7 / 5 : ℝ) ^ g ≤ (7 / 5 : ℝ) * (Real.sqrt 2) ^ g := by
      have h50 : (50 / 49 : ℝ) ^ (g / 2) = (2 : ℝ) ^ (g / 2) / ((7 / 5 : ℝ) ^ (2 * (g / 2))) := by
        rw [pow_mul, ← div_pow]
        congr 1; norm_num
      rw [h50, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hge : g ≤ 2 * (g / 2) + 1 := by omega
      have hnum : (7 / 5 : ℝ) ^ g ≤ (7 / 5 : ℝ) ^ (2 * (g / 2) + 1) :=
        pow_le_pow_right₀ (by norm_num) hge
      rw [pow_succ] at hnum
      have h2le : (2 : ℝ) ^ (g / 2) ≤ (Real.sqrt 2) ^ g := two_pow_le_sqrt2_pow (by omega)
      have hmul := mul_le_mul h2le hnum (by positivity) (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hratio (by positivity : (0 : ℝ) ≤ (7 / 5 : ℝ) ^ g)
    have hsqrt_nn : (0 : ℝ) ≤ (Real.sqrt 2) ^ g := by positivity
    nlinarith
  exact le_trans hsum hbern

private lemma sum_validMin_q_mid (g q : ℕ) (hq : q = 3 ∨ q = 4 ∨ q = 5) :
    ∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = q), ((validMin g a).card : ℝ) ≤
      384 * (Real.sqrt 2) ^ g := by
  let S := (Finset.Ioo 0 g).filter (fun a => g / a = q)
  have hterm : ∀ a ∈ S, ((validMin g a).card : ℝ) ≤
      36 * (13 / 16 : ℝ) ^ ((g % a - 1) / 2) * (Real.sqrt 2) ^ g := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hbounds := Finset.mem_Ioo.mp ha.1
    by_cases hr0 : g % a = 0
    · have hdvd : a ∣ g := Nat.dvd_of_mod_eq_zero hr0
      rw [validMin_not_dvd ha.1 hdvd, Finset.card_empty]
      simp only [Nat.cast_zero]
      positivity
    · have hpair : ((validMin g a).card : ℝ) ≤
          ((validPairs (g / a)).card : ℝ) ^ ((g % a - 1) / 2) *
          ((validPairs (g / a - 1)).card : ℝ) ^ ((a - g % a - 1) / 2) *
          (((g / a + 1 : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast validMin_paired_card ha.1 (by omega) (by omega)
      rw [ha.2] at hpair
      have hq1 : ((validPairs q).card : ℝ) ≤ (13 / 16 : ℝ) * (2 : ℝ) ^ (q + 1) := by
        rcases hq with rfl | rfl | rfl
        · rw [validPairs_card_3]; norm_num
        · rw [validPairs_card_4]; norm_num
        · rw [validPairs_card_5]; norm_num
      have hq2 : ((validPairs (q - 1)).card : ℝ) ≤ (2 : ℝ) ^ q := by
        rcases hq with rfl | rfl | rfl
        · rw [show 3 - 1 = 2 from rfl, validPairs_card_2]; norm_num
        · rw [show 4 - 1 = 3 from rfl, validPairs_card_3]; norm_num
        · rw [show 5 - 1 = 4 from rfl, validPairs_card_4]; norm_num
      have hq3 : (((q + 1 : ℕ) : ℝ)) ^ 2 ≤ 36 := by
        rcases hq with rfl | rfl | rfl <;> norm_num
      have hp1 : ((validPairs q).card : ℝ) ^ ((g % a - 1) / 2) ≤
          ((13 / 16 : ℝ) * (2 : ℝ) ^ (q + 1)) ^ ((g % a - 1) / 2) :=
        pow_le_pow_left₀ (by positivity) hq1 _
      have hp2 : ((validPairs (q - 1)).card : ℝ) ^ ((a - g % a - 1) / 2) ≤
          ((2 : ℝ) ^ q) ^ ((a - g % a - 1) / 2) :=
        pow_le_pow_left₀ (by positivity) hq2 _
      rw [mul_pow, ← pow_mul] at hp1; rw [← pow_mul] at hp2
      have hexp : 2 * ((q + 1) * ((g % a - 1) / 2) + q * ((a - g % a - 1) / 2)) ≤ g := by
        have hdiv := Nat.div_add_mod g a
        have hmod := Nat.mod_lt g hbounds.1
        rw [ha.2] at hdiv
        have h1 : 2 * ((g % a - 1) / 2) ≤ g % a := by omega
        have h2 : 2 * ((a - g % a - 1) / 2) ≤ a - g % a := by omega
        have h3 : (q + 1) * (2 * ((g % a - 1) / 2)) ≤ (q + 1) * (g % a) := Nat.mul_le_mul_left _ h1
        have h4 : q * (2 * ((a - g % a - 1) / 2)) ≤ q * (a - g % a) := Nat.mul_le_mul_left _ h2
        have h5 : (q + 1) * (g % a) + q * (a - g % a) = a * q + g % a := by
          rw [Nat.mul_sub_left_distrib]
          have hle : q * (g % a) ≤ q * a := Nat.mul_le_mul_left q (le_of_lt hmod)
          have hcomm : q * a = a * q := mul_comm q a
          have hexp1 : (q + 1) * (g % a) = q * (g % a) + g % a := by ring
          omega
        linarith
      have h2pow : (2 : ℝ) ^ ((q + 1) * ((g % a - 1) / 2)) *
          (2 : ℝ) ^ (q * ((a - g % a - 1) / 2)) ≤ (Real.sqrt 2) ^ g := by
        rw [← pow_add]
        exact two_pow_le_sqrt2_pow hexp
      have hmul12 : ((validPairs q).card : ℝ) ^ ((g % a - 1) / 2) *
          ((validPairs (q - 1)).card : ℝ) ^ ((a - g % a - 1) / 2) ≤
          (13 / 16 : ℝ) ^ ((g % a - 1) / 2) * (Real.sqrt 2) ^ g := by
        have h := mul_le_mul hp1 hp2 (by positivity) (by positivity)
        have hrew : (13 / 16 : ℝ) ^ ((g % a - 1) / 2) *
            (2 : ℝ) ^ ((q + 1) * ((g % a - 1) / 2)) *
            (2 : ℝ) ^ (q * ((a - g % a - 1) / 2)) =
            (13 / 16 : ℝ) ^ ((g % a - 1) / 2) *
            ((2 : ℝ) ^ ((q + 1) * ((g % a - 1) / 2)) *
            (2 : ℝ) ^ (q * ((a - g % a - 1) / 2))) := by ring
        rw [hrew] at h
        exact le_trans h (mul_le_mul_of_nonneg_left h2pow (by positivity))
      have hfinal := mul_le_mul hmul12 hq3 (by positivity) (by positivity)
      linarith
  have hS_sub : S.filter (fun a => 0 < g % a) ⊆ S := Finset.filter_subset _ _
  have hsum1 : ∑ a ∈ S, ((validMin g a).card : ℝ) ≤
      ∑ a ∈ S.filter (fun a => 0 < g % a),
        36 * (13 / 16 : ℝ) ^ ((g % a - 1) / 2) * (Real.sqrt 2) ^ g := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun a => 0 < g % a)]
    have hzero : ∑ a ∈ S.filter (fun a => ¬(0 < g % a)), ((validMin g a).card : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_filter] at ha
      have haS := Finset.mem_filter.mp ha.1
      have hr0 : g % a = 0 := by omega
      rw [validMin_not_dvd haS.1 (Nat.dvd_of_mod_eq_zero hr0), Finset.card_empty]
      simp
    rw [hzero, add_zero]
    exact Finset.sum_le_sum fun a ha => hterm a (Finset.mem_filter.mp ha).1
  have hinj : Set.InjOn (fun a => g % a) ((S.filter (fun a => 0 < g % a)) : Set ℕ) := by
    intro a1 ha1 a2 ha2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioo] at ha1 ha2
    have h1 := Nat.div_add_mod g a1
    have h2 := Nat.div_add_mod g a2
    rw [ha1.1.2] at h1
    rw [ha2.1.2] at h2
    dsimp only at heq
    have hqpos : 0 < q := by omega
    nlinarith
  have hmap : (S.filter (fun a => 0 < g % a)).image (fun a => g % a) ⊆ Finset.Ioo 0 g := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioo] at ha
    exact Finset.mem_Ioo.mpr ⟨ha.2, lt_trans (Nat.mod_lt g ha.1.1.1) ha.1.1.2⟩
  have hsum2 : ∑ a ∈ S.filter (fun a => 0 < g % a),
      36 * (13 / 16 : ℝ) ^ ((g % a - 1) / 2) * (Real.sqrt 2) ^ g ≤
      36 * (Real.sqrt 2) ^ g * ∑ r ∈ Finset.Ioo 0 g, (13 / 16 : ℝ) ^ ((r - 1) / 2) := by
    have hrew : ∑ a ∈ S.filter (fun a => 0 < g % a),
        36 * (13 / 16 : ℝ) ^ ((g % a - 1) / 2) * (Real.sqrt 2) ^ g =
        36 * (Real.sqrt 2) ^ g *
        ∑ a ∈ S.filter (fun a => 0 < g % a), (13 / 16 : ℝ) ^ ((g % a - 1) / 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.sum_image (f := fun r => (13 / 16 : ℝ) ^ ((r - 1) / 2)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
  have hgeom : ∑ r ∈ Finset.Ioo 0 g, (13 / 16 : ℝ) ^ ((r - 1) / 2) ≤ 32 / 3 := by
    have h1 := sum_Ioo_div_le (f := fun k => (13 / 16 : ℝ) ^ k) (fun _ => by positivity) (by omega : 0 < 2) g
    have h2 := geom_sum_le_inv (c := (13 / 16 : ℝ)) (by norm_num) (by norm_num) g
    have h3 : (2 : ℝ) * (1 - 13 / 16 : ℝ)⁻¹ = 32 / 3 := by norm_num
    nlinarith
  have h384 : 36 * (Real.sqrt 2) ^ g * (32 / 3) = 384 * (Real.sqrt 2) ^ g := by ring
  calc ∑ a ∈ S, ((validMin g a).card : ℝ)
      ≤ 36 * (Real.sqrt 2) ^ g * ∑ r ∈ Finset.Ioo 0 g, (13 / 16 : ℝ) ^ ((r - 1) / 2) :=
        le_trans hsum1 hsum2
    _ ≤ 36 * (Real.sqrt 2) ^ g * (32 / 3) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 384 * (Real.sqrt 2) ^ g := h384

private lemma validMin_q2_single {g a : ℕ} (ha : a ∈ Finset.Ioo 0 g)
    (hq2 : g / a = 2) (hr0 : 0 < g % a) :
    ((validMin g a).card : ℝ) ≤
      ((1 / 2 : ℝ) ^ ((g % a - 1) / 2) +
        2 * ((g % a : ℕ) : ℝ) * (53 / 64 : ℝ) ^ ((g % a - 1) / 8)) * (Real.sqrt 2) ^ g := by
  set r := g % a with hr_def
  set m := (r - 1) / 2 with hm_def
  have hbounds := Finset.mem_Ioo.mp ha
  have hr_lt : r < a := Nat.mod_lt g hbounds.1
  have hg : g = 2 * a + r := by
    have := Nat.div_add_mod g a
    rw [hq2] at this
    change a * 2 + r = g at this
    linarith
  let S_empty := (validMin g a).filter fun A => ∀ c ∈ Finset.Ioo 0 r, a + c ∉ A
  let S_s : ℕ → Finset (Finset ℕ) := fun s =>
    (validMin g a).filter fun A => a + s ∈ A ∧ ∀ c ∈ Finset.Ioo 0 s, a + c ∉ A
  have hcover : validMin g a ⊆ S_empty ∪ (Finset.Ioo 0 r).biUnion S_s := by
    intro A hA
    by_cases hex : ∃ c ∈ Finset.Ioo 0 r, a + c ∈ A
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      let T_A := (Finset.Ioo 0 r).filter fun c => a + c ∈ A
      have hne : T_A.Nonempty := by
        rcases hex with ⟨c, hc, hmem⟩
        exact ⟨c, Finset.mem_filter.mpr ⟨hc, hmem⟩⟩
      let s := T_A.min' hne
      have hs_mem := Finset.mem_filter.mp (Finset.min'_mem T_A hne)
      refine ⟨s, hs_mem.1, Finset.mem_filter.mpr ⟨hA, hs_mem.2, ?_⟩⟩
      intro c hc hca
      have hcs : c ∈ T_A := Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp hc).1, lt_trans (Finset.mem_Ioo.mp hc).2 (Finset.mem_Ioo.mp hs_mem.1).2⟩, hca⟩
      have hle := Finset.min'_le T_A c hcs
      have hlt := (Finset.mem_Ioo.mp hc).2
      omega
    · push Not at hex
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hex⟩)
  have hcard_le : (validMin g a).card ≤ S_empty.card + ∑ s ∈ Finset.Ioo 0 r, (S_s s).card := by
    calc (validMin g a).card
        ≤ (S_empty ∪ (Finset.Ioo 0 r).biUnion S_s).card := Finset.card_le_card hcover
      _ ≤ S_empty.card + ((Finset.Ioo 0 r).biUnion S_s).card := Finset.card_union_le _ _
      _ ≤ S_empty.card + ∑ s ∈ Finset.Ioo 0 r, (S_s s).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hempty_real : (S_empty.card : ℝ) ≤ (1 / 2 : ℝ) ^ ((r - 1) / 2) * (Real.sqrt 2) ^ g := by
    have h1 : (S_empty.card : ℝ) ≤ (2 : ℝ) ^ (a - 2) := by
      exact_mod_cast validMin_q2_empty_card ha hq2 hr0
    have h2 : (2 : ℝ) ^ (a - 2) * (2 : ℝ) ^ ((r - 1) / 2) ≤ (Real.sqrt 2) ^ g := by
      rw [← pow_add]
      exact two_pow_le_sqrt2_pow (by omega)
    have h3 : (2 : ℝ) ^ (a - 2) ≤ (1 / 2 : ℝ) ^ ((r - 1) / 2) * (Real.sqrt 2) ^ g := by
      rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      exact h2
    exact le_trans h1 h3
  have hs_real : ∀ s ∈ Finset.Ioo 0 r,
      ((S_s s).card : ℝ) ≤ 2 * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g := by
    intro s hs
    have hsb := Finset.mem_Ioo.mp hs
    have hbase : (2 : ℝ) ^ (a - r - 1) * (8 : ℝ) ^ m ≤ (Real.sqrt 2) ^ g := by
      have h8 : (8 : ℝ) ^ m = (2 : ℝ) ^ (3 * m) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      rw [h8, ← pow_add]
      exact two_pow_le_sqrt2_pow (by omega)
    by_cases hsm : s ≤ m / 2
    · let P8 := (Finset.Icc 1 (m - s)).filter fun c => ((c - 1) / s) % 2 = 0
      have hlt_nat := validMin_q2_s_lt_card ha hq2 hr0 hs
      have hlt_real : ((S_s s).card : ℝ) ≤
          2 * (2 : ℝ) ^ (a - r - 1) * (53 : ℝ) ^ P8.card * (8 : ℝ) ^ (m - 2 * P8.card) := by
        exact_mod_cast hlt_nat
      have hP8_le : 2 * P8.card ≤ m := by
        have hsub : P8 ∪ P8.image (fun c => c + s) ⊆ Finset.Icc 1 m := by
          refine Finset.union_subset ?_ ?_
          · intro c hc; rw [Finset.mem_filter, Finset.mem_Icc] at hc; exact Finset.mem_Icc.mpr ⟨hc.1.1, by omega⟩
          · intro y hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
            rw [Finset.mem_filter, Finset.mem_Icc] at hc; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hdisj : Disjoint P8 (P8.image (fun c => c + s)) := by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          rw [Finset.mem_filter, Finset.mem_Icc] at hy1
          rcases Finset.mem_image.mp hy2 with ⟨c, hc, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Icc] at hc
          have hdiv : (c + s - 1) / s = (c - 1) / s + 1 := by
            rw [show c + s - 1 = c - 1 + s by omega, Nat.add_div_right _ hsb.1]
          omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (add_left_injective s), Nat.card_Icc] at hc
        omega
      have h53_rew : (53 : ℝ) ^ P8.card * (8 : ℝ) ^ (m - 2 * P8.card) =
          (53 / 64 : ℝ) ^ P8.card * (8 : ℝ) ^ m := by
        have h64 : (8 : ℝ) ^ m = (64 : ℝ) ^ P8.card * (8 : ℝ) ^ (m - 2 * P8.card) := by
          rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add,
            Nat.add_sub_of_le hP8_le]
        rw [h64, div_pow]
        field_simp
      have hP8_ge : (r - 1) / 8 ≤ P8.card := by
        have h1 := P8_card_ge (by omega : 1 ≤ s) (by omega : s ≤ m)
        change m - s ≤ 2 * P8.card at h1
        omega
      have hpow_le : (53 / 64 : ℝ) ^ P8.card ≤ (53 / 64 : ℝ) ^ ((r - 1) / 8) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hP8_ge
      calc ((S_s s).card : ℝ)
          ≤ 2 * (2 : ℝ) ^ (a - r - 1) * ((53 : ℝ) ^ P8.card * (8 : ℝ) ^ (m - 2 * P8.card)) := by
            linarith
        _ = 2 * (53 / 64 : ℝ) ^ P8.card * ((2 : ℝ) ^ (a - r - 1) * (8 : ℝ) ^ m) := by
            rw [h53_rew]; ring
        _ ≤ 2 * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g := by
            have h1 := mul_le_mul hpow_le hbase (by positivity) (by positivity)
            linarith
    · let k := min (s - 1) m
      have hge_nat := validMin_q2_s_ge_card ha hq2 hr0 hs
      have hge_real : ((S_s s).card : ℝ) ≤
          2 * (2 : ℝ) ^ (a - r - 1) * (6 : ℝ) ^ k * (8 : ℝ) ^ (m - k) := by
        exact_mod_cast hge_nat
      have hk_le : k ≤ m := min_le_right _ _
      have h6_rew : (6 : ℝ) ^ k * (8 : ℝ) ^ (m - k) = (6 / 8 : ℝ) ^ k * (8 : ℝ) ^ m := by
        have h8m : (8 : ℝ) ^ m = (8 : ℝ) ^ k * (8 : ℝ) ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        rw [h8m, div_pow]
        field_simp
      have hk_ge : (r - 1) / 8 ≤ k := by omega
      have hpow_le : (6 / 8 : ℝ) ^ k ≤ (53 / 64 : ℝ) ^ ((r - 1) / 8) := by
        calc (6 / 8 : ℝ) ^ k
            ≤ (53 / 64 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
          _ ≤ (53 / 64 : ℝ) ^ ((r - 1) / 8) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge
      calc ((S_s s).card : ℝ)
          ≤ 2 * (2 : ℝ) ^ (a - r - 1) * ((6 : ℝ) ^ k * (8 : ℝ) ^ (m - k)) := by linarith
        _ = 2 * (6 / 8 : ℝ) ^ k * ((2 : ℝ) ^ (a - r - 1) * (8 : ℝ) ^ m) := by
            rw [h6_rew]; ring
        _ ≤ 2 * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g := by
            have h1 := mul_le_mul hpow_le hbase (by positivity) (by positivity)
            linarith
  have hsum_s : ∑ s ∈ Finset.Ioo 0 r, ((S_s s).card : ℝ) ≤
      2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g := by
    calc ∑ s ∈ Finset.Ioo 0 r, ((S_s s).card : ℝ)
        ≤ ∑ _s ∈ Finset.Ioo 0 r, (2 * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g) :=
          Finset.sum_le_sum hs_real
      _ = ((Finset.Ioo 0 r).card : ℝ) * (2 * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (2 * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.Ioo 0 r).card ≤ r := by rw [Nat.card_Ioo]; omega
          exact_mod_cast this
      _ = 2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8) * (Real.sqrt 2) ^ g := by ring
  have hcard_real : ((validMin g a).card : ℝ) ≤
      (S_empty.card : ℝ) + ∑ s ∈ Finset.Ioo 0 r, ((S_s s).card : ℝ) := by
    exact_mod_cast hcard_le
  change ((validMin g a).card : ℝ) ≤
      ((1 / 2 : ℝ) ^ ((r - 1) / 2) +
        2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8)) * (Real.sqrt 2) ^ g
  linarith

private lemma sum_validMin_q2 (g : ℕ) :
    ∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = 2), ((validMin g a).card : ℝ) ≤
      16000 * (Real.sqrt 2) ^ g := by
  let S := (Finset.Ioo 0 g).filter (fun a => g / a = 2)
  let Spos := S.filter (fun a => 0 < g % a)
  have hsum1 : ∑ a ∈ S, ((validMin g a).card : ℝ) ≤
      ∑ a ∈ Spos, ((1 / 2 : ℝ) ^ ((g % a - 1) / 2) +
        2 * ((g % a : ℕ) : ℝ) * (53 / 64 : ℝ) ^ ((g % a - 1) / 8)) * (Real.sqrt 2) ^ g := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun a => 0 < g % a)]
    have hzero : ∑ a ∈ S.filter (fun a => ¬(0 < g % a)), ((validMin g a).card : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_filter] at ha
      have haS := Finset.mem_filter.mp ha.1
      rw [validMin_not_dvd haS.1 (Nat.dvd_of_mod_eq_zero (by omega)), Finset.card_empty]
      simp
    rw [hzero, add_zero]
    exact Finset.sum_le_sum fun a ha => by
      have ha1 := Finset.mem_filter.mp ha
      have ha2 := Finset.mem_filter.mp ha1.1
      exact validMin_q2_single ha2.1 ha2.2 ha1.2
  have hinj : Set.InjOn (fun a => g % a) (Spos : Set ℕ) := by
    intro a1 ha1 a2 ha2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioo] at ha1 ha2
    have h1 := Nat.div_add_mod g a1
    have h2 := Nat.div_add_mod g a2
    rw [ha1.1.2] at h1
    rw [ha2.1.2] at h2
    dsimp only at heq; omega
  have hmap : Spos.image (fun a => g % a) ⊆ Finset.Ioo 0 g := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioo] at ha
    exact Finset.mem_Ioo.mpr ⟨ha.2, lt_trans (Nat.mod_lt g ha.1.1.1) ha.1.1.2⟩
  have hsum2 : ∑ a ∈ Spos, ((1 / 2 : ℝ) ^ ((g % a - 1) / 2) +
      2 * ((g % a : ℕ) : ℝ) * (53 / 64 : ℝ) ^ ((g % a - 1) / 8)) * (Real.sqrt 2) ^ g ≤
      (Real.sqrt 2) ^ g * ∑ r ∈ Finset.Ioo 0 g,
        ((1 / 2 : ℝ) ^ ((r - 1) / 2) + 2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8)) := by
    rw [← Finset.sum_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.sum_image (f := fun r : ℕ => (1 / 2 : ℝ) ^ ((r - 1) / 2) + 2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
  have hpart1 : ∑ r ∈ Finset.Ioo 0 g, (1 / 2 : ℝ) ^ ((r - 1) / 2) ≤ 4 := by
    have h1 := sum_Ioo_div_le (f := fun k => (1 / 2 : ℝ) ^ k) (fun _ => by positivity) (by omega : 0 < 2) g
    have h2 := geom_sum_le_inv (c := (1 / 2 : ℝ)) (by norm_num) (by norm_num) g
    have h3 : (2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 4 := by norm_num
    nlinarith
  have hpart2 : ∑ r ∈ Finset.Ioo 0 g, 2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8) ≤ 15996 := by
    have hterm_r : ∀ r ∈ Finset.Ioo 0 g,
        2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8) ≤
        176 * (58 / 64 : ℝ) ^ ((r - 1) / 8) := by
      intro r hr
      set k := (r - 1) / 8
      have hr_le : (r : ℝ) ≤ 8 * ((k : ℝ) + 1) := by
        have : r ≤ 8 * (k + 1) := by omega
        exact_mod_cast this
      have hbern : (k : ℝ) + 1 ≤ 11 * (58 / 53 : ℝ) ^ k := by
        have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 5 / 53) k
        have h2 : (1 + 5 / 53 : ℝ) = 58 / 53 := by norm_num
        rw [h2] at h1
        nlinarith
      have h58 : (58 / 53 : ℝ) ^ k * (53 / 64 : ℝ) ^ k = (58 / 64 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; norm_num
      have hprod : 2 * (r : ℝ) * (53 / 64 : ℝ) ^ k ≤
          176 * ((58 / 53 : ℝ) ^ k * (53 / 64 : ℝ) ^ k) := by
        have h2r : 2 * (r : ℝ) ≤ 176 * (58 / 53 : ℝ) ^ k := by nlinarith
        have := mul_le_mul_of_nonneg_right h2r (by positivity : (0 : ℝ) ≤ (53 / 64 : ℝ) ^ k)
        linarith
      rwa [h58] at hprod
    calc ∑ r ∈ Finset.Ioo 0 g, 2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8)
        ≤ ∑ r ∈ Finset.Ioo 0 g, 176 * (58 / 64 : ℝ) ^ ((r - 1) / 8) := Finset.sum_le_sum hterm_r
      _ = 176 * ∑ r ∈ Finset.Ioo 0 g, (58 / 64 : ℝ) ^ ((r - 1) / 8) := by rw [Finset.mul_sum]
      _ ≤ 176 * ((8 : ℝ) * (1 - 58 / 64 : ℝ)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have h1 := sum_Ioo_div_le (f := fun k => (58 / 64 : ℝ) ^ k) (fun _ => by positivity) (by omega : 0 < 8) g
          have h2 := geom_sum_le_inv (c := (58 / 64 : ℝ)) (by norm_num) (by norm_num) g
          nlinarith
      _ ≤ 15996 := by norm_num
  have hsum_all : ∑ r ∈ Finset.Ioo 0 g,
      ((1 / 2 : ℝ) ^ ((r - 1) / 2) + 2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8)) ≤ 16000 := by
    rw [Finset.sum_add_distrib]
    linarith
  calc ∑ a ∈ S, ((validMin g a).card : ℝ)
      ≤ (Real.sqrt 2) ^ g * ∑ r ∈ Finset.Ioo 0 g,
          ((1 / 2 : ℝ) ^ ((r - 1) / 2) + 2 * (r : ℝ) * (53 / 64 : ℝ) ^ ((r - 1) / 8)) :=
        le_trans hsum1 hsum2
    _ ≤ (Real.sqrt 2) ^ g * 16000 := mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = 16000 * (Real.sqrt 2) ^ g := by ring

private lemma upper_bound_real (g : ℕ) :
    ((validSet g).card : ℝ) ≤ 18000 * (Real.sqrt 2) ^ g := by
  have hle : ((validSet g).card : ℝ) ≤ 1 + ∑ a ∈ Finset.Ioo 0 g, ((validMin g a).card : ℝ) := by
    exact_mod_cast validSet_card_le_sum_validMin g
  have h1 : (1 : ℝ) ≤ (Real.sqrt 2) ^ g := one_le_pow₀ one_le_sqrt2
  have hpart : Finset.Ioo 0 g =
      ((Finset.Ioo 0 g).filter fun a => g / a = 1) ∪
      ((Finset.Ioo 0 g).filter fun a => g / a = 2) ∪
      ((Finset.Ioo 0 g).filter fun a => g / a = 3) ∪
      ((Finset.Ioo 0 g).filter fun a => g / a = 4) ∪
      ((Finset.Ioo 0 g).filter fun a => g / a = 5) ∪
      ((Finset.Ioo 0 g).filter fun a => 6 ≤ g / a) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · intro ha
      have hpos : 1 ≤ g / a := Nat.div_pos (le_of_lt ha.2) ha.1
      omega
    · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.1
  have hsum_union_le : ∀ s₁ s₂ : Finset ℕ,
      ∑ a ∈ s₁ ∪ s₂, ((validMin g a).card : ℝ) ≤
      (∑ a ∈ s₁, ((validMin g a).card : ℝ)) + (∑ a ∈ s₂, ((validMin g a).card : ℝ)) := by
    intro s₁ s₂
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun a => ((validMin g a).card : ℝ))
    have hnn : 0 ≤ ∑ a ∈ s₁ ∩ s₂, ((validMin g a).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hsum_le : ∑ a ∈ Finset.Ioo 0 g, ((validMin g a).card : ℝ) ≤
      (∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = 1), ((validMin g a).card : ℝ)) +
      (∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = 2), ((validMin g a).card : ℝ)) +
      (∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = 3), ((validMin g a).card : ℝ)) +
      (∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = 4), ((validMin g a).card : ℝ)) +
      (∑ a ∈ (Finset.Ioo 0 g).filter (fun a => g / a = 5), ((validMin g a).card : ℝ)) +
      (∑ a ∈ (Finset.Ioo 0 g).filter (fun a => 6 ≤ g / a), ((validMin g a).card : ℝ)) := by
    conv_lhs => rw [hpart]
    refine le_trans (hsum_union_le _ _) ?_
    refine add_le_add ?_ le_rfl
    refine le_trans (hsum_union_le _ _) ?_
    refine add_le_add ?_ le_rfl
    refine le_trans (hsum_union_le _ _) ?_
    refine add_le_add ?_ le_rfl
    refine le_trans (hsum_union_le _ _) ?_
    refine add_le_add ?_ le_rfl
    exact hsum_union_le _ _
  have b1 := sum_validMin_q1 g
  have b2 := sum_validMin_q2 g
  have b3 := sum_validMin_q_mid g 3 (Or.inl rfl)
  have b4 := sum_validMin_q_mid g 4 (Or.inr (Or.inl rfl))
  have b5 := sum_validMin_q_mid g 5 (Or.inr (Or.inr rfl))
  have b6 := sum_validMin_q6 g
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨1 / 4, 18000, by norm_num, by norm_num, 4, ?_⟩
  intro n hn
  have hcard : Set.ncard {S : AddSubmonoid ℕ | IsLeast {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S} n} =
      (validSet (n - 1)).card := ncard_eq_validSet_card (by omega)
  dsimp only
  rw [hcard]
  refine ⟨lower_bound_real hn, ?_⟩
  have hup := upper_bound_real (n - 1)
  have hpow : (Real.sqrt 2) ^ (n - 1) ≤ (Real.sqrt 2) ^ n :=
    pow_le_pow_right₀ one_le_sqrt2 (by omega)
  nlinarith
