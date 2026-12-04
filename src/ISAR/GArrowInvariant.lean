import ISAR.GArrowFlowCore

/-!
# The representation-free invariant layer of a `GArrowFlow`

A `GArrowFlow` is the I/S/A wiring structure of a chart: identity,
composition, coproduct choice, and feedback, with no `arr` and therefore no
host-function smuggling.  Its homomorphisms are realizations — the R-level
maps sitting strictly above that wiring.

The invariant layer of a chart is not another syntax and not a privileged
representing type.  It is the chart's exact hom-quotient: the point at which
the chart's observational equality *is* equality.  Representation-freeness is
therefore carried by the universal property, not by a chart-independent data
type.  Term calculi, flow languages, graphical machines, and future calculi are
charts or realization media; none is the invariant layer itself.

This module only assembles the quotient interface already constructed in
`GArrowFlowCore.lean` under invariant-layer names.  It introduces no new
semantic machinery.
-/

namespace ISAR

/-- The invariant layer of a `GArrowFlow` is its exact `HomEq`-quotient.

    There is deliberately no chart-independent invariant object here.  The
    layer is specified relative to each wiring chart and is characterized by
    unique factorization of exact realizations. -/
abbrev GArrowFlow.InvariantLayer (G : GArrowFlow) : GArrowFlow :=
  G.quot

/-- Observation in the invariant layer is exact equality. -/
theorem invariantLayer_exact (G : GArrowFlow) :
    (GArrowFlow.InvariantLayer G).IsExact :=
  G.quot_exact

/-- The canonical realization of a chart in its invariant layer. -/
def GArrowFlow.toInvariantLayer (G : GArrowFlow) :
    GArrowFlowHom G (GArrowFlow.InvariantLayer G) :=
  G.toQuot

/-- The invariant-layer universal property: every realization of `G` into an
    exact target descends to a realization out of the invariant layer. -/
def factorInvariantLayer {G H : GArrowFlow} (F : GArrowFlowHom G H)
    (hH : H.IsExact) :
    GArrowFlowHom (GArrowFlow.InvariantLayer G) H :=
  G.factorQuot F hH

/-- The descended realization agrees with the original realization on every
    chart representative. -/
theorem factorInvariantLayer_comm {G H : GArrowFlow} (F : GArrowFlowHom G H)
    (hH : H.IsExact) {a b : G.Obj} (f : G.Hom a b) :
    (factorInvariantLayer F hH).mapHom (G.toInvariantLayer.mapHom f) =
      F.mapHom f :=
  rfl

/-- Uniqueness half of the invariant-layer universal property. -/
theorem factorInvariantLayer_uniq {G H : GArrowFlow} (F : GArrowFlowHom G H)
    (hH : H.IsExact)
    (k : ∀ {a b : G.Obj},
      (GArrowFlow.InvariantLayer G).Hom a b → H.Hom (F.mapObj a) (F.mapObj b))
    (hk : ∀ {a b} (f : G.Hom a b),
      k (G.toInvariantLayer.mapHom f) = F.mapHom f)
    {a b : G.Obj} (q : (GArrowFlow.InvariantLayer G).Hom a b) :
    k q = (factorInvariantLayer F hH).mapHom q :=
  G.factorQuot_uniq F hH k hk q

/-- Realizations between charts descend functorially to realizations between
    their invariant layers.  This is R sitting strictly above the quotient:
    representative-dependent structure is mapped first, then observed exactly. -/
def GArrowFlowHom.mapInvariantLayer {G1 G2 : GArrowFlow}
    (F : GArrowFlowHom G1 G2) :
    GArrowFlowHom (GArrowFlow.InvariantLayer G1) (GArrowFlow.InvariantLayer G2) :=
  F.mapQuot

end ISAR
