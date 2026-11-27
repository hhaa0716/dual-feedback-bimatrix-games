import Feedback.Cube.ForestInterface
namespace Feedback.CubeCover.Computed

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

private def subtree00008_leaf00 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨290984034304,299037097984⟩,⟨274877906944,282930970624⟩⟩ where
  tree := .leaf (-15348010 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf01 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨290984034304,299037097984⟩,⟨274877906944,282930970624⟩⟩ where
  tree := .leaf (-38481216 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf02 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨290984034304,299037097984⟩,⟨282930970624,290984034304⟩⟩ where
  tree := .leaf (-9596356 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf03 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨290984034304,299037097984⟩,⟨282930970624,290984034304⟩⟩ where
  tree := .leaf (-17494349 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf04 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨299037097984,307090161664⟩,⟨274877906944,282930970624⟩⟩ where
  tree := .leaf (-3654653 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf05 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨299037097984,307090161664⟩,⟨282930970624,290984034304⟩⟩ where
  tree := .leaf (-22987958 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf06 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨299037097984,307090161664⟩,⟨282930970624,290984034304⟩⟩ where
  tree := .leaf (-20447850 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf07 : Piece .b0 ⟨⟨283467841536,292057776128⟩,⟨290984034304,307090161664⟩,⟨274877906944,282930970624⟩⟩ where
  tree := .leaf (-22718236 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf08 : Piece .b0 ⟨⟨283467841536,292057776128⟩,⟨290984034304,299037097984⟩,⟨282930970624,290984034304⟩⟩ where
  tree := .leaf (-25100189 : ℤ)
  correct := by decide +kernel

private def subtree00008_leaf09 : Piece .b0 ⟨⟨283467841536,292057776128⟩,⟨299037097984,307090161664⟩,⟨282930970624,290984034304⟩⟩ where
  tree := .leaf (-24875400 : ℤ)
  correct := by decide +kernel

def subtree00008 : Piece .b0 ⟨⟨274877906944,292057776128⟩,⟨290984034304,307090161664⟩,⟨274877906944,290984034304⟩⟩ :=
  (.merge .z (.merge .u (.merge .v (.merge .z subtree00008_leaf00 subtree00008_leaf01) (.merge .z subtree00008_leaf02 subtree00008_leaf03)) (.merge .v subtree00008_leaf04 (.merge .z subtree00008_leaf05 subtree00008_leaf06))) (.merge .v subtree00008_leaf07 (.merge .u subtree00008_leaf08 subtree00008_leaf09)))

private def subtree00009_leaf00 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨290984034304,295010566144⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-4095730 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf01 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨290984034304,295010566144⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-12585452 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf02 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨295010566144,299037097984⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-15205076 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf03 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨295010566144,299037097984⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-21301986 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf04 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨290984034304,295010566144⟩,⟨299037097984,303063629824⟩⟩ where
  tree := .leaf (-11589474 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf05 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨290984034304,295010566144⟩,⟨303063629824,307090161664⟩⟩ where
  tree := .leaf (-10901390 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf06 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨290984034304,295010566144⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-1646484 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf07 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨295010566144,299037097984⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-7989141 : ℤ)
  correct := by decide +kernel

private def subtree00009_leaf08 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨295010566144,299037097984⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-9778965 : ℤ)
  correct := by decide +kernel

def subtree00009 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨290984034304,299037097984⟩,⟨290984034304,307090161664⟩⟩ :=
  (.merge .v (.merge .u (.merge .z subtree00009_leaf00 subtree00009_leaf01) (.merge .z subtree00009_leaf02 subtree00009_leaf03)) (.merge .u (.merge .z (.merge .v subtree00009_leaf04 subtree00009_leaf05) subtree00009_leaf06) (.merge .z subtree00009_leaf07 subtree00009_leaf08)))

private def subtree00010_leaf00 : Piece .b0 ⟨⟨283467841536,287762808832⟩,⟨290984034304,299037097984⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-12525070 : ℤ)
  correct := by decide +kernel

private def subtree00010_leaf01 : Piece .b0 ⟨⟨287762808832,292057776128⟩,⟨290984034304,299037097984⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-31224115 : ℤ)
  correct := by decide +kernel

private def subtree00010_leaf02 : Piece .b0 ⟨⟨283467841536,287762808832⟩,⟨290984034304,295010566144⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-10933782 : ℤ)
  correct := by decide +kernel

private def subtree00010_leaf03 : Piece .b0 ⟨⟨283467841536,287762808832⟩,⟨295010566144,299037097984⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-16673451 : ℤ)
  correct := by decide +kernel

private def subtree00010_leaf04 : Piece .b0 ⟨⟨287762808832,292057776128⟩,⟨290984034304,299037097984⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-6963689 : ℤ)
  correct := by decide +kernel

def subtree00010 : Piece .b0 ⟨⟨283467841536,292057776128⟩,⟨290984034304,299037097984⟩,⟨290984034304,307090161664⟩⟩ :=
  (.merge .v (.merge .z subtree00010_leaf00 subtree00010_leaf01) (.merge .z (.merge .u subtree00010_leaf02 subtree00010_leaf03) subtree00010_leaf04))

private def subtree00011_leaf00 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨299037097984,303063629824⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-14212493 : ℤ)
  correct := by decide +kernel

private def subtree00011_leaf01 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨303063629824,307090161664⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-24420931 : ℤ)
  correct := by decide +kernel

private def subtree00011_leaf02 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨299037097984,303063629824⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-4772763 : ℤ)
  correct := by decide +kernel

private def subtree00011_leaf03 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨303063629824,307090161664⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-20163851 : ℤ)
  correct := by decide +kernel

private def subtree00011_leaf04 : Piece .b0 ⟨⟨283467841536,292057776128⟩,⟨299037097984,307090161664⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-6272974 : ℤ)
  correct := by decide +kernel

private def subtree00011_leaf05 : Piece .b0 ⟨⟨283467841536,287762808832⟩,⟨299037097984,307090161664⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-14002775 : ℤ)
  correct := by decide +kernel

private def subtree00011_leaf06 : Piece .b0 ⟨⟨287762808832,292057776128⟩,⟨299037097984,307090161664⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-23609111 : ℤ)
  correct := by decide +kernel

def subtree00011 : Piece .b0 ⟨⟨274877906944,292057776128⟩,⟨299037097984,307090161664⟩,⟨290984034304,307090161664⟩⟩ :=
  (.merge .z (.merge .v (.merge .u subtree00011_leaf00 subtree00011_leaf01) (.merge .u subtree00011_leaf02 subtree00011_leaf03)) (.merge .v subtree00011_leaf04 (.merge .z subtree00011_leaf05 subtree00011_leaf06)))

end Feedback.CubeCover.Computed
