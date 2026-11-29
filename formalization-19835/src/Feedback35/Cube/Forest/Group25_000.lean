import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p200_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuzLLzLLzuvLLvLLvuLLLvuzLLuLLuzvuLLuLvLLzLLzvuvLLvLLzLvuLLvLLuLvuzLLuLLLvuzvLLzLvLLvLLvzuLLuLvLLzLLzvuzLLvLLvuLLvLLvuzvuLLLuzLLzvLLuLLuzLLzvuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p201_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuvLLzLvLLzLvuLLLvuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p202_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLuLLuvzLLLvzvLLLuzLLzvLLLuzLLzvuLLvLLvuvzLLuLvLLvLLvuzLLLvzvLLLuzLLzvLLzLLzvuLLvLLvuvzuLLzLvLLuLvzLLzLvLLuLvzuvLLuLLvLLvuzLLLuzvLLLuzLLzvuLLzLLzvLLzLvuLLvLLvuvLLzLLzuLLvLuvuzLLzLvLLzLvuLLuLvLLuLvuzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p203_0000 : Piece .b3 ⟨⟨1099511627776, 1340029796352⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvzLLvLLvzuLLvLLvzvLLuLvLLuLvzLLvLLvzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p204_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨274877906944, 1305670057984⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzuLLLzuvLLzLLvLLvzuLLzLLzuvuLLuLvLLLzuLLuvuvLLvLLvzLLuLvLLuLvzuLLzLLvLLvzuvLLLzuLLuvLLLzuLLuvzLLzLLzuLLuvLLzLLzuLLuvzuLLvLLvzLLvLLvzuvuLLzLLzuLLuvLLzLLzuLLzLLzuvuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p205_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨274877906944, 1305670057984⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvuLLuvLLuLvLLuLvuLLvLLvuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p206_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨1305670057984, 2336462209024⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzuLLzvLLzLLzuLLzLLzuvzLLuLLuzLLzvLLzLLzuLLzLLzuvzuLLzLvLLuLvzLLzLvLLuLvzuvLLuLLuzLLzvLLuLLuzLLzvuLLuLLuzLLLuzvLLuLLuzLLzvuzLLzLvLLzLvuLLzLLzvLLzLLzvuzvuLLLvuLLvLLvuzLLuLLuzvLLvLLvuLLvLLvuzLLuLLuzvuvLLzLLzvLLzLLzvuLLzLvLLvuvLLuLLuzLLzvLLuLLuzLLzvuLLzLLzvLLzLvuvzLLvLLvzLLLvzuLLvLLvuvLLLuzLLzvLLvLLuLvzuLLzLvLLzLvuvzuLLvLuLLvLLvuzLLuLLuzvLLuLvLLvLuLLuvzuvu"
  ok := by rw [← fastPass_eq]; native_decide

def p207_0000 : Piece .b3 ⟨⟨1340029796352, 1580547964928⟩, ⟨1305670057984, 2336462209024⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzvLLzLLzvuLLvLLvuvLLzLLzvLLzLLzvuLLvLLvuvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
