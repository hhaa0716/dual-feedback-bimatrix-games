import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p184_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p185_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p186_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p187_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

def p188_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLuLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p189_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p190_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p191_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
