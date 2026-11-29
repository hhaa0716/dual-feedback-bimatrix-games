import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p176_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLuLLvLuLLuLvLLvuvLLLvLuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p177_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLvLLvuvLLvLuLLuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p178_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLLuvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p179_0000 : Piece .b2 ⟨⟨1030792151040, 1065151889408⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p180_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLuLLuLLvLLvuvLLLvLuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p181_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvuLLvLLvuvLLvLuLLuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p182_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLLuvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p183_0000 : Piece .b2 ⟨⟨1065151889408, 1099511627776⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
