import ISAR.HFSetEncoding

namespace ISAR

noncomputable def ISKQuotient.empty : ISKQuotient :=
  HF_encode HF.empty

noncomputable def ISKQuotient.pair (x y : ISKQuotient) : ISKQuotient :=
  HF_encode (HF.pair (decode_layer x) (decode_layer y))

noncomputable def ISKQuotient.union (x y : ISKQuotient) : ISKQuotient :=
  HF_encode (HF.union (decode_layer x) (decode_layer y))

theorem HF_encode_empty : HF_encode HF.empty = ISKQuotient.empty := rfl

theorem HF_encode_pair (x y : HF) :
    HF_encode (HF.pair x y) = ISKQuotient.pair (HF_encode x) (HF_encode y) := by
  unfold ISKQuotient.pair
  apply HF_encode_eq_of_ExtEq
  exact ExtEq_pair (ExtEq.symm (decode_layer_HF_encode x))
    (ExtEq.symm (decode_layer_HF_encode y))

theorem HF_encode_union (x y : HF) :
    HF_encode (HF.union x y) = ISKQuotient.union (HF_encode x) (HF_encode y) := by
  unfold ISKQuotient.union
  apply HF_encode_eq_of_ExtEq
  exact ExtEq_union (ExtEq.symm (decode_layer_HF_encode x))
    (ExtEq.symm (decode_layer_HF_encode y))

end ISAR
