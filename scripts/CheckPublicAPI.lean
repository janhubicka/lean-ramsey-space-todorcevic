import RamseySpace

open RamseySpace

universe u v uR vR uS vS

example {S : ApproximationSystem.{u,v}} (R : AbstractRamseySpace S)
    (hclosed : S.IsTychonoffClosed) :
    IsTopologicalRamseySpaceTextbook (S := S) :=
  abstractEllentuck_textbook R hclosed

example {P : TwoSorted.System.{uR,vR,uS,vS}}
    (R : TwoSorted.AbstractRamseySystem P)
    (hclosed : P.Red.IsTychonoffClosed) :
    TwoSorted.AbstractRamseyConclusion R :=
  TwoSorted.abstractRamsey_textbook R hclosed

example {S : ApproximationSystem.{u,v}} {T : ApproximationSystem.{uR,vR}}
    (P : NeighborhoodProjection S T)
    (h : IsTopologicalRamseySpaceTextbook (S := S)) :
    IsTopologicalRamseySpaceTextbook (S := T) :=
  P.topologicalRamseySpace h

#print axioms RamseySpace.Finitization.ofProperPrefix
#print axioms RamseySpace.TwoSorted.abstractRamsey_textbook
#print axioms RamseySpace.NeighborhoodProjection.topologicalRamseySpace
