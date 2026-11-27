import Feedback.Cube.ForestInterface
namespace Feedback.CubeCover.Computed

set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

def subtree00000 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨274877906944,290984034304⟩,⟨274877906944,290984034304⟩⟩ where
  tree := (.split .v (.split .u (.split .z (.leaf (-2025720 : ℤ)) (.leaf (-23915235 : ℤ))) (.leaf (-1605154 : ℤ))) (.split .u (.split .z (.split .v (.leaf (-1159079 : ℤ)) (.split .u (.leaf (-6084003 : ℤ)) (.leaf (-7988896 : ℤ)))) (.split .v (.leaf (-21994271 : ℤ)) (.leaf (-14129599 : ℤ)))) (.split .z (.split .u (.leaf (-1710931 : ℤ)) (.leaf (-8522725 : ℤ))) (.leaf (-5607590 : ℤ)))))
  correct := by decide +kernel

def subtree00001 : Piece .b0 ⟨⟨283467841536,292057776128⟩,⟨274877906944,290984034304⟩,⟨274877906944,290984034304⟩⟩ where
  tree := (.split .v (.split .u (.leaf (-42990417 : ℤ)) (.leaf (-49044069 : ℤ))) (.split .u (.split .z (.leaf (-13997579 : ℤ)) (.leaf (-41789331 : ℤ))) (.leaf (-2801679 : ℤ))))
  correct := by decide +kernel

def subtree00002 : Piece .b0 ⟨⟨274877906944,283467841536⟩,⟨274877906944,282930970624⟩,⟨290984034304,299037097984⟩⟩ where
  tree := (.split .z (.split .u (.split .v (.split .z (.leaf (-4453991 : ℤ)) (.leaf (-13923162 : ℤ))) (.split .z (.split .v (.leaf (-6292036 : ℤ)) (.leaf (-4326473 : ℤ))) (.leaf (-8302880 : ℤ)))) (.split .v (.split .z (.leaf (-6113015 : ℤ)) (.leaf (-14385779 : ℤ))) (.split .z (.leaf (-1334749 : ℤ)) (.leaf (-8530744 : ℤ))))) (.split .v (.leaf (-4530942 : ℤ)) (.split .u (.leaf (-10957072 : ℤ)) (.leaf (-11685100 : ℤ)))))
  correct := by decide +kernel

def subtree00003 : Piece .b0 ⟨⟨274877906944,279172874240⟩,⟨274877906944,282930970624⟩,⟨299037097984,307090161664⟩⟩ where
  tree := (.split .u (.split .z (.split .v (.split .u (.leaf (-2794932 : ℤ)) (.leaf (-3103695 : ℤ))) (.split .u (.leaf (-3035835 : ℤ)) (.leaf (-3239163 : ℤ)))) (.split .v (.leaf (-4947294 : ℤ)) (.leaf (-3884363 : ℤ)))) (.split .v (.split .z (.split .u (.leaf (-3994630 : ℤ)) (.leaf (-5469291 : ℤ))) (.leaf (-5078763 : ℤ))) (.split .z (.split .u (.leaf (-4021265 : ℤ)) (.leaf (-5389426 : ℤ))) (.leaf (-4027312 : ℤ)))))
  correct := by decide +kernel

end Feedback.CubeCover.Computed
