import Target
import Mathlib.Data.Fintype.Powerset

open CartesianZeroForcing

universe u

private theorem number_eq_of_bounds {V : Type u} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (hS : IsZeroForcingSet G S)
    (lower : ∀ U : Finset V, U.card < S.card → ¬ IsZeroForcingSet G U) :
    number G = S.card := by
  have feasible : Set.Nonempty {n : ℕ | ∃ U : Finset V, IsZeroForcingSet G U ∧ U.card = n} :=
    ⟨S.card, S, hS, rfl⟩
  obtain ⟨U, hU, hcard⟩ := Nat.sInf_mem feasible
  refine Nat.le_antisymm (Nat.sInf_le ⟨S, hS, rfl⟩) ?_
  by_contra! h
  exact lower U (hcard ▸ h) hU

private instance fortDecidable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) : Decidable (IsFort G F) := by
  unfold IsFort ExistsUnique
  infer_instance

private instance zeroForcingSetDecidable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsZeroForcingSet G S) := by
  unfold IsZeroForcingSet
  infer_instance

private def edge : SimpleGraph (Fin 2) := ⊤

private def edgeWithIsolatedVertex : SimpleGraph (Fin 3) where
  Adj x y := x ≠ y ∧ x.val < 2 ∧ y.val < 2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance edgeAdjDecidable : DecidableRel edge.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y))

private instance edgeWithIsolatedAdjDecidable : DecidableRel edgeWithIsolatedVertex.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ x.val < 2 ∧ y.val < 2))

private instance productAdjDecidable :
    DecidableRel (edge.boxProd edgeWithIsolatedVertex).Adj := by
  intro x y
  rw [SimpleGraph.boxProd_adj]
  infer_instance

private theorem edgeNumber : number edge = 1 := by
  exact number_eq_of_bounds edge {0} (by decide) (by decide)

private theorem edgeWithIsolatedNumber : number edgeWithIsolatedVertex = 2 := by
  exact number_eq_of_bounds edgeWithIsolatedVertex {0, 2} (by decide) (by decide)

private theorem productNumber : number (edge.boxProd edgeWithIsolatedVertex) = 3 := by
  exact number_eq_of_bounds (edge.boxProd edgeWithIsolatedVertex)
    {(0, 0), (0, 1), (0, 2)} (by decide) (by decide)

private theorem starCliquePath_hasNeighbor {V : Type u} {G : SimpleGraph V}
    (h : IsStarCliquePath G) (x : V) : ∃ y, G.Adj x y := by
  obtain ⟨k, vertices, pieces, join, cover, edges, size, _, _, _, shape⟩ := h
  obtain ⟨i, hxi⟩ := cover x
  have other (v : V) : ∃ y ∈ vertices i, y ≠ v := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (size i)
    by_cases h : a = v
    · exact ⟨b, hb, fun hbv => hab (h.trans hbv.symm)⟩
    · exact ⟨a, ha, h⟩
  rcases shape i with clique | ⟨⟨c, hc, star⟩, _⟩
  · obtain ⟨y, hy, hne⟩ := other x
    exact ⟨y, (edges x y).2 ⟨i, (clique x y).2 ⟨hxi, hy, hne.symm⟩⟩⟩
  · by_cases hxc : x = c
    · obtain ⟨y, hy, hne⟩ := other c
      exact ⟨y, (edges x y).2 ⟨i, (star x y).2 (Or.inl ⟨hxc, hy, hne⟩)⟩⟩
    · exact ⟨c, (edges x c).2 ⟨i, (star x c).2 (Or.inr ⟨rfl, hxi, hxc⟩)⟩⟩

/-- The pair consisting of an edge and an edge with an isolated vertex attains equality. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have equal : number (edge.boxProd edgeWithIsolatedVertex) =
      number edge * number edgeWithIsolatedVertex + 1 := by
    rw [productNumber, edgeNumber, edgeWithIsolatedNumber]
  have isolated : ∀ y, ¬ edgeWithIsolatedVertex.Adj 2 y := by decide
  have classes := h (Fin 2) (Fin 3) edge edgeWithIsolatedVertex
    ⟨0, 1, by decide⟩ ⟨0, 1, by decide⟩ equal
  rcases classes with ⟨_, hpath⟩ | ⟨⟨_, hcomplete⟩, _⟩
  · obtain ⟨y, hy⟩ := starCliquePath_hasNeighbor hpath 2
    exact isolated y hy
  · apply isolated 0
    rw [hcomplete]
    decide
