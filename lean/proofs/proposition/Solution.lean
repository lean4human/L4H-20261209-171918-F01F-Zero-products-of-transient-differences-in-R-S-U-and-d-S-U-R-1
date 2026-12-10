import Target

/-! Proof that d(S_U, R) = 1. Every positive multiple of (A, i) has support A, and its level
is 0 exactly when i = 0. An idempotent has level 0 or 2, so the chosen idempotent e(s) equals s
at level 0 and is (A, 2) otherwise. Any product of two factors X^s - X^e(s) therefore vanishes
(all four products equal X^(A ∪ B, 2)), while the single factor for (∅, 1) is nonzero. -/

variable {U : Type} [DecidableEq U]

theorem wang_add_supp (x y : WangSU U) : (x + y).supp = x.supp ∪ y.supp := rfl

theorem wang_add_lvl (x y : WangSU U) : (x + y).lvl.val = min 2 (x.lvl.val + y.lvl.val) := rfl

omit [DecidableEq U] in
theorem wang_ext : ∀ {x y : WangSU U}, x.supp = y.supp → x.lvl.val = y.lvl.val → x = y
  | ⟨A, i⟩, ⟨B, j⟩, h1, h2 => by
    change A = B at h1
    change i.val = j.val at h2
    subst h1
    rw [Fin.ext h2]

/-- Every positive multiple of `s` has the support of `s` and level zero exactly when `s` does. -/
theorem wang_nsmul_succ (s : WangSU U) : ∀ n : ℕ,
    ((n + 1) • s).supp = s.supp ∧ (((n + 1) • s).lvl.val = 0 ↔ s.lvl.val = 0)
  | 0 => by
    rw [zero_add, one_nsmul]
    exact ⟨rfl, Iff.rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := wang_nsmul_succ s n
    rw [succ_nsmul]
    refine ⟨?_, ?_⟩
    · rw [wang_add_supp, h1, Finset.union_self]
    · rw [wang_add_lvl]
      by_cases hs : s.lvl.val = 0
      · have h3 := h2.mpr hs
        rw [h3, hs]
        simp
      · have h3 := mt h2.mp hs
        constructor
        · intro h
          omega
        · intro h
          exact absurd h hs

theorem wang_two_idem (s : WangSU U) : (s + s) + (s + s) = s + s := by
  apply wang_ext
  · simp only [wang_add_supp, Finset.union_self]
  · simp only [wang_add_lvl]
    omega

theorem wang_idem_spec (s : WangSU U) :
    (∃ n : ℕ, 1 ≤ n ∧ n • s = wangIdem s) ∧ wangIdem s + wangIdem s = wangIdem s :=
  Classical.epsilon_spec (p := fun e : WangSU U => (∃ n : ℕ, 1 ≤ n ∧ n • s = e) ∧ e + e = e)
    ⟨s + s, ⟨2, by norm_num, two_nsmul s⟩, wang_two_idem s⟩

theorem wang_idem_supp (s : WangSU U) : (wangIdem s).supp = s.supp := by
  obtain ⟨⟨n, hn, hns⟩, -⟩ := wang_idem_spec s
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← hns]
  exact (wang_nsmul_succ s m).1

theorem wang_idem_lvl_zero (s : WangSU U) : (wangIdem s).lvl.val = 0 ↔ s.lvl.val = 0 := by
  obtain ⟨⟨n, hn, hns⟩, -⟩ := wang_idem_spec s
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← hns]
  exact (wang_nsmul_succ s m).2

theorem wang_idem_lvl_ne_one (s : WangSU U) : (wangIdem s).lvl.val ≠ 1 := by
  have h := (wang_idem_spec s).2
  have h2 := congrArg (fun x : WangSU U => x.lvl.val) h
  simp only [wang_add_lvl] at h2
  omega

theorem wang_idem_eq_of_lvl_zero (s : WangSU U) (hs : s.lvl.val = 0) : wangIdem s = s :=
  wang_ext (wang_idem_supp s) (by rw [hs]; exact (wang_idem_lvl_zero s).mpr hs)

theorem wang_add_eq_two {x y : WangSU U} (hx : x.lvl.val ≠ 0) (hy : y.lvl.val ≠ 0) :
    x + y = ⟨x.supp ∪ y.supp, 2⟩ := by
  apply wang_ext
  · rw [wang_add_supp]
  · rw [wang_add_lvl]
    show min 2 (x.lvl.val + y.lvl.val) = 2
    omega

theorem wang_mk_add_mk (A B : Finset U) (i j : Fin 3) (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    (⟨A, i⟩ : WangSU U) + ⟨B, j⟩ = ⟨A ∪ B, 2⟩ :=
  wang_add_eq_two hi hj

theorem wang_factor_mul (R : Type) [CommRing R] (x y : WangSU U) :
    (AddMonoidAlgebra.single x (1 : R) - AddMonoidAlgebra.single (wangIdem x) 1) *
      (AddMonoidAlgebra.single y (1 : R) - AddMonoidAlgebra.single (wangIdem y) 1) = 0 := by
  by_cases hx : x.lvl.val = 0
  · rw [wang_idem_eq_of_lvl_zero x hx, sub_self, zero_mul]
  by_cases hy : y.lvl.val = 0
  · rw [wang_idem_eq_of_lvl_zero y hy, sub_self, mul_zero]
  have hex : (wangIdem x).lvl.val ≠ 0 := fun h => hx ((wang_idem_lvl_zero x).mp h)
  have hey : (wangIdem y).lvl.val ≠ 0 := fun h => hy ((wang_idem_lvl_zero y).mp h)
  have e1 := wang_add_eq_two hx hy
  have e2 := wang_add_eq_two hx hey
  have e3 := wang_add_eq_two hex hy
  have e4 := wang_add_eq_two hex hey
  simp only [wang_idem_supp] at e2 e3 e4
  simp only [sub_mul, mul_sub, AddMonoidAlgebra.single_mul_single, mul_one, e1, e2, e3, e4,
    sub_self]

theorem wang_single_sub_ne (R : Type) [CommRing R] [Nontrivial R] (x : WangSU U)
    (hx : wangIdem x ≠ x) (r : R) :
    AddMonoidAlgebra.single x (1 : R) - AddMonoidAlgebra.single (wangIdem x) r ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  rw [AddMonoidAlgebra.single_inj] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hx h1.symm
  · exact one_ne_zero h1

theorem wang_idem_ne_one (A : Finset U) : wangIdem (⟨A, 1⟩ : WangSU U) ≠ ⟨A, 1⟩ := by
  intro h
  have h1 := wang_idem_lvl_ne_one (⟨A, 1⟩ : WangSU U)
  rw [h] at h1
  exact h1 rfl

theorem wang_good_singleton (R : Type) [CommRing R] [Nontrivial R] :
    wangGoodSeq (S := WangSU U) R [(⟨∅, 1⟩ : WangSU U)] := by
  intro c hc
  show (List.ofFn (n := 0 + 1) fun i =>
      (AddMonoidAlgebra.single ([(⟨∅, 1⟩ : WangSU U)].get i) (1 : R) -
        AddMonoidAlgebra.single (wangIdem ([(⟨∅, 1⟩ : WangSU U)].get i)) (c i))).prod ≠ 0
  rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact wang_single_sub_ne R _ (wang_idem_ne_one (U := U) ∅) _

theorem wang_not_good (R : Type) [CommRing R] [Nontrivial R] (T : List (WangSU U))
    (hT : 2 ≤ T.length) : ¬ wangGoodSeq (S := WangSU U) R T := by
  intro hgood
  rcases T with _ | ⟨s0, _ | ⟨s1, rest⟩⟩
  · simp at hT
  · simp at hT
  · apply hgood (fun _ => 1) (fun _ => one_ne_zero)
    show (List.ofFn ((fun s : WangSU U => AddMonoidAlgebra.single s (1 : R) -
      AddMonoidAlgebra.single (wangIdem s) 1) ∘ (s0 :: s1 :: rest).get)).prod = 0
    rw [← List.map_ofFn, List.ofFn_get]
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, wang_factor_mul R s0 s1, zero_mul]

theorem wang_d_eq_one (R : Type) [CommRing R] [Nontrivial R] : wangD (WangSU U) R = 1 := by
  unfold wangD
  apply le_antisymm
  · apply iSup₂_le
    intro T hT
    by_contra hlt
    have h1 : (1 : ℕ∞) < T.length := not_le.mp hlt
    have h2 : 1 < T.length := by exact_mod_cast h1
    exact wang_not_good R T h2 hT
  · refine le_iSup₂_of_le (f := fun (T : List (WangSU U)) (_ : wangGoodSeq R T) => (T.length : ℕ∞))
      [(⟨∅, 1⟩ : WangSU U)] (wang_good_singleton R) ?_
    simp


theorem wishpool_solution : wishpool_target_prop := by
  intro U _ R _ _
  refine ⟨fun A B => ?_, wang_d_eq_one R⟩
  have h1 : (1 : Fin 3).val ≠ 0 := by decide
  have h2 : (2 : Fin 3).val ≠ 0 := by decide
  simp only [sub_mul, mul_sub, AddMonoidAlgebra.single_mul_single, mul_one,
    wang_mk_add_mk A B 1 1 h1 h1, wang_mk_add_mk A B 1 2 h1 h2, wang_mk_add_mk A B 2 1 h2 h1,
    wang_mk_add_mk A B 2 2 h2 h2, sub_self]
