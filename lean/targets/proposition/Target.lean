import Mathlib

-- Source (note.tex, eq. (model)): $S_U=\Pf(U)\times\{0,1,2\}$ with
-- $(A,i)+(B,j)=(A\cup B,\min\{2,i+j\})$; identity $(\varnothing,0)$.
-- An element $(A,k)$ is `⟨A, k⟩` with `A : Finset U` (finite subset of U), `k : Fin 3`.
structure WangSU (U : Type) where
  supp : Finset U
  lvl : Fin 3

def WangSU.add {U : Type} [DecidableEq U] (x y : WangSU U) : WangSU U :=
  ⟨x.supp ∪ y.supp, ⟨min 2 (x.lvl.val + y.lvl.val), by omega⟩⟩

instance WangSU.instAdd (U : Type) [DecidableEq U] : Add (WangSU U) := ⟨WangSU.add⟩

instance WangSU.instZero (U : Type) : Zero (WangSU U) := ⟨⟨∅, 0⟩⟩

instance WangSU.instAddCommMonoid (U : Type) [DecidableEq U] : AddCommMonoid (WangSU U) where
  nsmul := nsmulRec
  add_assoc x y z := by
    show WangSU.add (WangSU.add x y) z = WangSU.add x (WangSU.add y z)
    simp only [WangSU.add, WangSU.mk.injEq, Finset.union_assoc, true_and]
    apply Fin.ext
    simp only
    omega
  zero_add x := by
    show WangSU.add ⟨∅, 0⟩ x = x
    cases x with
    | mk A k =>
      simp only [WangSU.add, WangSU.mk.injEq, Finset.empty_union, true_and]
      apply Fin.ext
      have := k.isLt
      simp only [Fin.val_zero]
      omega
  add_zero x := by
    show WangSU.add x ⟨∅, 0⟩ = x
    cases x with
    | mk A k =>
      simp only [WangSU.add, WangSU.mk.injEq, Finset.union_empty, true_and]
      apply Fin.ext
      have := k.isLt
      simp only [Fin.val_zero]
      omega
  add_comm x y := by
    show WangSU.add x y = WangSU.add y x
    simp only [WangSU.add, WangSU.mk.injEq, Finset.union_comm, true_and]
    apply Fin.ext
    simp only
    omega

-- Source: "The cyclic semigroup $\langle s\rangle=\{ns:n\geq1\}$ has a unique idempotent $e(s)$."
noncomputable def wangIdem {S : Type} [AddMonoid S] (s : S) : S :=
  Classical.epsilon (fun e : S => (∃ n : ℕ, 1 ≤ n ∧ n • s = e) ∧ e + e = e)

-- Source: $F_T(c_1,\ldots,c_\ell)=\prod_{i}(X^{s_i}-c_iX^{e(s_i)})$ in the ordinary semigroup
-- algebra $R[S]$; a sequence is "good" when $F_T(c)\neq0$ for every choice of nonzero $c_i$.
def wangGoodSeq {S : Type} [AddMonoid S] (R : Type) [CommRing R] (T : List S) : Prop :=
  ∀ c : Fin T.length → R, (∀ i, c i ≠ 0) →
    (List.ofFn (fun i : Fin T.length =>
      (AddMonoidAlgebra.single (T.get i) (1 : R) -
        AddMonoidAlgebra.single (wangIdem (T.get i)) (c i) : AddMonoidAlgebra R S))).prod ≠ 0

-- Source: $d(S,R)$ is the supremum of the lengths of such sequences.
noncomputable def wangD (S : Type) [AddMonoid S] (R : Type) [CommRing R] : ℕ∞ :=
  ⨆ (T : List S) (_ : wangGoodSeq (S := S) R T), (T.length : ℕ∞)

-- Lemma (lem:algebra): in the ordinary semigroup algebra $R[S_U]$ (basis $X^s$,
-- $X^sX^t=X^{s+t}$, here `AddMonoidAlgebra.single s 1`),
-- $(X^{(A,1)}-X^{(A,2)})(X^{(B,1)}-X^{(B,2)})=0$, and $d(S_U,R)=1$.
def wishpool_target_prop : Prop :=
  ∀ (U : Type) [DecidableEq U] (R : Type) [CommRing R] [Nontrivial R],
    (∀ A B : Finset U,
      ((AddMonoidAlgebra.single (WangSU.mk A 1) (1 : R) -
          AddMonoidAlgebra.single (WangSU.mk A 2) (1 : R) : AddMonoidAlgebra R (WangSU U)) *
        (AddMonoidAlgebra.single (WangSU.mk B 1) (1 : R) -
          AddMonoidAlgebra.single (WangSU.mk B 2) (1 : R)) = 0)) ∧
    wangD (WangSU U) R = 1
