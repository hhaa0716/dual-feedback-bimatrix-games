import Feedback.Cube.ForestInterface
namespace Feedback.CubeCover.Computed

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

private def subtree00012_leaf00 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨274877906944,290984034304⟩,⟨274877906944,282930970624⟩⟩ where
  tree := .leaf (-1133305 : ℤ)
  correct := by decide +kernel

private def subtree00012_leaf01 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨274877906944,290984034304⟩,⟨282930970624,290984034304⟩⟩ where
  tree := .leaf (-16414279 : ℤ)
  correct := by decide +kernel

private def subtree00012_leaf02 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨274877906944,290984034304⟩,⟨274877906944,290984034304⟩⟩ where
  tree := .leaf (-45279816 : ℤ)
  correct := by decide +kernel

private def subtree00012_leaf03 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨290984034304,307090161664⟩,⟨274877906944,290984034304⟩⟩ where
  tree := .leaf (-1792140 : ℤ)
  correct := by decide +kernel

private def subtree00012_leaf04 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨290984034304,307090161664⟩,⟨274877906944,290984034304⟩⟩ where
  tree := .leaf (-54185235 : ℤ)
  correct := by decide +kernel

def subtree00012 : Piece .b0 ⟨⟨292057776128,309237645312⟩,⟨274877906944,307090161664⟩,⟨274877906944,290984034304⟩⟩ :=
  (.merge .u (.merge .z (.merge .v subtree00012_leaf00 subtree00012_leaf01) subtree00012_leaf02) (.merge .z subtree00012_leaf03 subtree00012_leaf04))

private def subtree00013_leaf00 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨274877906944,282930970624⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-11535306 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf01 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨282930970624,290984034304⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-15107471 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf02 : Piece .b0 ⟨⟨292057776128,296352743424⟩,⟨274877906944,282930970624⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-30208653 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf03 : Piece .b0 ⟨⟨296352743424,300647710720⟩,⟨274877906944,282930970624⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-42638120 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf04 : Piece .b0 ⟨⟨292057776128,296352743424⟩,⟨282930970624,290984034304⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-25173708 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf05 : Piece .b0 ⟨⟨296352743424,300647710720⟩,⟨282930970624,290984034304⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-38470032 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf06 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨274877906944,290984034304⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-51476897 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf07 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨274877906944,282930970624⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-47567426 : ℤ)
  correct := by decide +kernel

private def subtree00013_leaf08 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨282930970624,290984034304⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-40579799 : ℤ)
  correct := by decide +kernel

def subtree00013 : Piece .b0 ⟨⟨292057776128,309237645312⟩,⟨274877906944,290984034304⟩,⟨290984034304,307090161664⟩⟩ :=
  (.merge .z (.merge .v (.merge .u subtree00013_leaf00 subtree00013_leaf01) (.merge .u (.merge .z subtree00013_leaf02 subtree00013_leaf03) (.merge .z subtree00013_leaf04 subtree00013_leaf05))) (.merge .v subtree00013_leaf06 (.merge .u subtree00013_leaf07 subtree00013_leaf08)))

private def subtree00014_leaf00 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨290984034304,299037097984⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-28574548 : ℤ)
  correct := by decide +kernel

private def subtree00014_leaf01 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨299037097984,307090161664⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-49889358 : ℤ)
  correct := by decide +kernel

private def subtree00014_leaf02 : Piece .b0 ⟨⟨292057776128,296352743424⟩,⟨290984034304,299037097984⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-26460311 : ℤ)
  correct := by decide +kernel

private def subtree00014_leaf03 : Piece .b0 ⟨⟨296352743424,300647710720⟩,⟨290984034304,299037097984⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-43861067 : ℤ)
  correct := by decide +kernel

private def subtree00014_leaf04 : Piece .b0 ⟨⟨292057776128,300647710720⟩,⟨299037097984,307090161664⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-17048901 : ℤ)
  correct := by decide +kernel

private def subtree00014_leaf05 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨290984034304,307090161664⟩,⟨290984034304,299037097984⟩⟩ where
  tree := .leaf (-52127363 : ℤ)
  correct := by decide +kernel

private def subtree00014_leaf06 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨290984034304,299037097984⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-43151291 : ℤ)
  correct := by decide +kernel

private def subtree00014_leaf07 : Piece .b0 ⟨⟨300647710720,309237645312⟩,⟨299037097984,307090161664⟩,⟨299037097984,307090161664⟩⟩ where
  tree := .leaf (-55602316 : ℤ)
  correct := by decide +kernel

def subtree00014 : Piece .b0 ⟨⟨292057776128,309237645312⟩,⟨290984034304,307090161664⟩,⟨290984034304,307090161664⟩⟩ :=
  (.merge .z (.merge .v (.merge .u subtree00014_leaf00 subtree00014_leaf01) (.merge .u (.merge .z subtree00014_leaf02 subtree00014_leaf03) subtree00014_leaf04)) (.merge .v subtree00014_leaf05 (.merge .u subtree00014_leaf06 subtree00014_leaf07)))

private def subtree00015_leaf00 : Piece .b0 ⟨⟨274877906944,277025390592⟩,⟨274877906944,276891172864⟩,⟨307090161664,311116693504⟩⟩ where
  tree := .leaf (-3307054 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf01 : Piece .b0 ⟨⟨274877906944,277025390592⟩,⟨276891172864,278904438784⟩,⟨307090161664,311116693504⟩⟩ where
  tree := .leaf (-3509816 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf02 : Piece .b0 ⟨⟨277025390592,279172874240⟩,⟨274877906944,278904438784⟩,⟨307090161664,311116693504⟩⟩ where
  tree := .leaf (-3997923 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf03 : Piece .b0 ⟨⟨274877906944,277025390592⟩,⟨274877906944,278904438784⟩,⟨311116693504,313129959424⟩⟩ where
  tree := .leaf (-5200655 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf04 : Piece .b0 ⟨⟨274877906944,277025390592⟩,⟨274877906944,278904438784⟩,⟨313129959424,315143225344⟩⟩ where
  tree := .leaf (-7390320 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf05 : Piece .b0 ⟨⟨277025390592,279172874240⟩,⟨274877906944,278904438784⟩,⟨311116693504,315143225344⟩⟩ where
  tree := .leaf (-5318921 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf06 : Piece .b0 ⟨⟨274877906944,277025390592⟩,⟨278904438784,280917704704⟩,⟨307090161664,311116693504⟩⟩ where
  tree := .leaf (-4291365 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf07 : Piece .b0 ⟨⟨274877906944,277025390592⟩,⟨280917704704,282930970624⟩,⟨307090161664,311116693504⟩⟩ where
  tree := .leaf (-5669609 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf08 : Piece .b0 ⟨⟨277025390592,279172874240⟩,⟨278904438784,282930970624⟩,⟨307090161664,311116693504⟩⟩ where
  tree := .leaf (-4358666 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf09 : Piece .b0 ⟨⟨274877906944,277025390592⟩,⟨278904438784,282930970624⟩,⟨311116693504,315143225344⟩⟩ where
  tree := .leaf (-1715499 : ℤ)
  correct := by decide +kernel

private def subtree00015_leaf10 : Piece .b0 ⟨⟨277025390592,279172874240⟩,⟨278904438784,282930970624⟩,⟨311116693504,315143225344⟩⟩ where
  tree := .leaf (-5681177 : ℤ)
  correct := by decide +kernel

def subtree00015 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨274877906944,282930970624⟩,⟨307090161664,315143225344⟩⟩ :=
  (.merge .u (.merge .v (.merge .z (.merge .u subtree00015_leaf00 subtree00015_leaf01) subtree00015_leaf02) (.merge .z (.merge .v subtree00015_leaf03 subtree00015_leaf04) subtree00015_leaf05)) (.merge .v (.merge .z (.merge .u subtree00015_leaf06 subtree00015_leaf07) subtree00015_leaf08) (.merge .z subtree00015_leaf09 subtree00015_leaf10)))

end Feedback.CubeCover.Computed
