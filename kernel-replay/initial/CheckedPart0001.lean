import Feedback.Cube.ForestInterface
namespace Feedback.CubeCover.Computed

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

def subtree00004 : Piece .b0 ⟨⟨279172874240,283467841536⟩,⟨274877906944,282930970624⟩,⟨299037097984,307090161664⟩⟩ where
  tree := (.split .u (.split .z (.split .v (.leaf (-12342680 : ℤ)) (.leaf (-10202978 : ℤ))) (.leaf (-5698310 : ℤ))) (.split .v (.leaf (-7156348 : ℤ)) (.leaf (-5028126 : ℤ))))
  correct := by decide +kernel

def subtree00005 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨282930970624,290984034304⟩,⟨290984034304,299037097984⟩⟩ where
  tree := (.split .z (.split .u (.split .v (.leaf (-4867687 : ℤ)) (.split .z (.leaf (-5168784 : ℤ)) (.leaf (-11168370 : ℤ)))) (.split .v (.leaf (-11338570 : ℤ)) (.leaf (-6058285 : ℤ)))) (.split .u (.split .v (.leaf (-20296571 : ℤ)) (.leaf (-13126323 : ℤ))) (.leaf (-3537713 : ℤ))))
  correct := by decide +kernel

def subtree00006 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨282930970624,290984034304⟩,⟨299037097984,307090161664⟩⟩ where
  tree := (.split .z (.split .u (.split .v (.split .z (.leaf (-2565663 : ℤ)) (.leaf (-7488480 : ℤ))) (.split .z (.leaf (-2363454 : ℤ)) (.leaf (-6209499 : ℤ)))) (.split .v (.leaf (-3202930 : ℤ)) (.leaf (-2768718 : ℤ)))) (.split .u (.split .v (.leaf (-8369660 : ℤ)) (.leaf (-6013906 : ℤ))) (.split .v (.leaf (-11931919 : ℤ)) (.leaf (-9344161 : ℤ)))))
  correct := by decide +kernel

def subtree00007 : Piece .b0 ⟨⟨283467841536,292057776128⟩,⟨274877906944,290984034304⟩,⟨290984034304,307090161664⟩⟩ where
  tree := (.split .v (.split .u (.split .z (.split .v (.leaf (-25064488 : ℤ)) (.leaf (-15694675 : ℤ))) (.leaf (-10542157 : ℤ))) (.split .z (.split .v (.leaf (-26573583 : ℤ)) (.leaf (-17218205 : ℤ))) (.leaf (-16933863 : ℤ)))) (.split .u (.split .z (.split .u (.leaf (-7306653 : ℤ)) (.leaf (-5927306 : ℤ))) (.leaf (-5926411 : ℤ))) (.split .z (.split .u (.leaf (-6581581 : ℤ)) (.leaf (-7553842 : ℤ))) (.leaf (-5677087 : ℤ)))))
  correct := by decide +kernel

end Feedback.CubeCover.Computed
