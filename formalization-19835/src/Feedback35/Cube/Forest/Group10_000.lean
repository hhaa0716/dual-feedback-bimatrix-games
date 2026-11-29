import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p080_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLuLLuLvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p081_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuvLLuLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p082_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p083_0000 : Piece .b1 ⟨⟨824633720832, 858993459200⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p084_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLuLLuLLuvLLvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p085_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuvLLuLvu"
  ok := by rw [← fastPass_eq]; native_decide

def p086_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLvLuv"
  ok := by rw [← fastPass_eq]; native_decide

def p087_0000 : Piece .b1 ⟨⟨858993459200, 893353197568⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
