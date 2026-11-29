import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p024_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p025_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p026_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p027_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p028_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p029_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p030_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p031_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
