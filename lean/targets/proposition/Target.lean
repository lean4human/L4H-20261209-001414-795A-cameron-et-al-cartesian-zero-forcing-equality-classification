import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat

universe u

/-- A nonempty vertex set that no outside vertex can enter by a first force. -/
def CartesianZeroForcing.IsFort {V : Type u} (G : SimpleGraph V) (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ x ∉ F, ¬ ∃! y, y ∈ F ∧ G.Adj x y

/-- By Theorem 1.3, a zero forcing set is a set meeting every fort. -/
def CartesianZeroForcing.IsZeroForcingSet {V : Type u}
    (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ F, CartesianZeroForcing.IsFort G F → ∃ x ∈ F, x ∈ S

/-- The least size of a zero forcing set. The full vertex set is feasible. -/
noncomputable def CartesianZeroForcing.number {V : Type u} [Fintype V]
    (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, CartesianZeroForcing.IsZeroForcingSet G S ∧ S.card = n}

/-- The edges of a clique with vertex set `S`. -/
def CartesianZeroForcing.IsCliqueOn {V : Type u} (P : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y, P.Adj x y ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y

/-- The edges of a star with vertex set `S` and center `c`. -/
def CartesianZeroForcing.IsStarOn {V : Type u}
    (P : SimpleGraph V) (S : Finset V) (c : V) : Prop :=
  c ∈ S ∧ ∀ x y, P.Adj x y ↔ (x = c ∧ y ∈ S ∧ y ≠ c) ∨ (y = c ∧ x ∈ S ∧ x ≠ c)

/-- Definition 5.2. The indexed pieces cover the graph, and each gluing
vertex incident to a star piece is a leaf of that piece. -/
def CartesianZeroForcing.IsStarCliquePath {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (vertices : Fin (k + 1) → Finset V)
    (pieces : Fin (k + 1) → SimpleGraph V) (join : Fin k → V),
    (∀ x, ∃ i, x ∈ vertices i) ∧
    (∀ x y, G.Adj x y ↔ ∃ i, (pieces i).Adj x y) ∧
    (∀ i, 2 ≤ (vertices i).card) ∧
    (∀ i : Fin k, ∀ x, x ∈ vertices i.castSucc ∧ x ∈ vertices i.succ ↔ x = join i) ∧
    (∀ i j : Fin (k + 1), i.val + 1 < j.val → Disjoint (vertices i) (vertices j)) ∧
    Function.Injective join ∧
    ∀ i, CartesianZeroForcing.IsCliqueOn (pieces i) (vertices i) ∨
      ((∃ c, CartesianZeroForcing.IsStarOn (pieces i) (vertices i) c) ∧
        ∀ j : Fin k, (i = j.castSucc ∨ i = j.succ) → ∃! y, (pieces i).Adj (join j) y)

/-- A complete graph of order at least two. -/
def CartesianZeroForcing.IsNontrivialComplete {V : Type u} [Fintype V]
    (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧ G = ⊤

/-- Cameron, Hogben, Kenter, Mojallal and Schuerger, Question 5.7 in arXiv:2310.17904v3. -/
def wishpool_target_prop : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    (∃ x y, G.Adj x y) → (∃ x y, H.Adj x y) →
    CartesianZeroForcing.number (G.boxProd H) =
      CartesianZeroForcing.number G * CartesianZeroForcing.number H + 1 →
    (CartesianZeroForcing.IsNontrivialComplete G ∧ CartesianZeroForcing.IsStarCliquePath H) ∨
      (CartesianZeroForcing.IsNontrivialComplete H ∧ CartesianZeroForcing.IsStarCliquePath G)
