import Z2BM4.Source.IntrinsicGeometry

namespace Item1IntrinsicRepresentatives

open YesMetaZFC.BMS Item1IntrinsicGeometry

theorem preservedEdge {w v : World} (parents : ∀ i < w.active, ∀ k,
    parent k v.matrix.val.raw i = parent k w.matrix.val.raw i) {k i j} (before : j < w.active)
    (e : isAncestor w.matrix.val.raw k i j = true) : isAncestor v.matrix.val.raw k i j = true :=
  (isAncestor_congr_below (fun i hi => parents i (Nat.lt_of_le_of_lt hi before) k)).trans e

end Item1IntrinsicRepresentatives
