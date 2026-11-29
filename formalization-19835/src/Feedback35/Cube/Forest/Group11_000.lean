import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p088_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p089_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p090_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p091_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p092_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p093_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p094_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p095_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
