import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p208_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLuLLuvzLLvLLvzuLLzLuLLzLLzuvLLuLLuvuzLLzLLzuLLvLuLLuuzuLLLuzLLzuLLLuvLLuLLzLuvzLLvLLLuvzuvLLzLLzuLLzLLzvLLzLLzvuvLLzLuLLvLLvuvuzLLzLuLLvLuLLuzvLLuLLvLuvLLLuvuzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p209_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLzLLzvLLzLLzvuzLLuLLzLLzuzvLLvLLzLLzvLLvuzLLLzLuzvuLLLzvLLLzvuLLLuvLLvuzLLvLLvuLLvLuzuLLuLvLLuLLuzLLzLLzuvzLLuLvLLzLLuvzuLLvLLzLvzLLvLLvzuuvzLLvLLuLLzvzLLLuzvLLLvzLLzvuLLuLLuzLLzuLLLvzLLzuLLLuzuvzuLLuLvLLzLLzuLLuvzLLvLLuLvzuLLvLLuLvzLLvLLvzuLLLvzLLzuvLLLvzLLzuLLzLLzuvuzLLvLLvzLLLvzuLLzLLzuLLuvLLuLLuvuzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p210_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuzLLzuLLuLLuLzvLLLzvuLLvLLvuLLuuzv"
  ok := by rw [← fastPass_eq]; native_decide

def p211_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzvLLzLvuLLvLLvuuLLzLLzuLLzLLzuvLLzLuLLuvuzLLzLLzuLLvLLvuzLLuLLuzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p212_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨2336462209024, 3367254360064⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLzuLLLvzLLzuvLLLuvLLvuLLuLLzvLLzuvzLLuLLzLuvLLuLLzLLzuvzuLLuLLuzLLzuLLvLLvzLLLvzuvLLvLuLLuLLuvzLLuLLuzuLLuLvLLvLLvuzLLvLLuzuvzLLzLLzuLLzLLzuvLLzLLzvLLzLLzvuzuvLLvLLvuLLuLLuvzLLuLLvLuzuLLuLLuvLLzLLzvLLvuzLLvLLvLLvuzuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p213_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨2336462209024, 3367254360064⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLLuzvLLzLLzvuLLzLLzvLLLzvuuLLvLuLLvLLvzLLvLLvzuvLLuLLvLLvuvzLLuLLzLLzuvLLLuvzuLLLzLuvLLvzLLLuvLLvzuuvLLvLLLuvzLLvLLvzuLLLvLuvLLuLLuvzLLLuvLLvzuvLLLvzLLvuLLvLLvzLLLvzuvuzLLLvzLLzuLLzLuvLLzLvLLLzvzLLvLLvzuLLLzLvzLLLvzuvzLLzLLzuLLuvLLvLLvzLLzuLLzLLzuvzuLLvLLzLuLvzLLvLLzLvzuvLLzLLzuLLzLLzvLLLzvzLLzLvLLLzvzuvLLzLLzuLLzLLzuvzLLzLuLLvLLvuLLvLLvuzvLLuLLzLuvzuLLuLvLLzLuLLuvzLLzvLLzLLzuLLzLuvLLLuvzLLvLLuLvzvzLLuLLvLuzLLzvLLvLLvuLLvLLvuzLLvLLuLvzvzuvzLLuLvLLzLLzuLLzLuvzLLvLLuLLuvzuLLvLLzLvzLLLvzuvLLuLLvLuLLuzvLLLuvzLLLzvLLvzuLLLuzLLzvLLvLuLLuzLLLuLvzvzLLzLvLLuLzLLLuzvzuvzuvLLvLLvuLLuuLLvLuLLuzLLuLzuvLLvLuLLzLLzuvLLuLLuvuzLLvLLuLvzLLLvzuLLzLLzuvLLLzvLLvuLLvLuzLLzLvLLzLLzvzLLvLLzLvzuvzLLLvzLLzuLLzLLzuvLLuLLuzLLLvzLLLvzuvzuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p214_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨3367254360064, 4398046511104⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuzLLvLLuzvLLzLLzvuLLzLLzvLLzLLzvuu"
  ok := by rw [← fastPass_eq]; native_decide

def p215_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨3367254360064, 4398046511104⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLzLLzuvLLLuvLLvuzLLLuvLLuzuLLzLLzuLLzvLLzLvuLLzLLzLLzuvLLzLLzvuzLLvLLvuLLLzvLLvuzuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
