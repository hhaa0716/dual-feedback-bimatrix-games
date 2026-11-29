import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p016_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p017_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p018_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p019_0000 : Piece .b0 ⟨⟨274877906944, 412316860416⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLu"
  ok := by rw [← fastPass_eq]; native_decide

def p020_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuvLLvuLLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p021_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p022_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLv"
  ok := by rw [← fastPass_eq]; native_decide

def p023_0000 : Piece .b0 ⟨⟨412316860416, 549755813888⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
