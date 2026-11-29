import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p168_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLvLLvuLLuvuLLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p169_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p170_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuvLLvvLLuLLuvLLvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p171_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p172_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLvvLLvLLvuLLuvLLuLvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p173_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p174_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuvLLuLvvLLuLLuvLLvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p175_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
