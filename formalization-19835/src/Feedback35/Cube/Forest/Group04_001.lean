import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p037_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨274877906944, 1305670057984⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLLvuLLuvuLLvLLvuvLLvLLLvzuLLLzuvLLLvzLLLvzuLLvLLuzvuLLuLvLLzLvuvuLLvLvLLuLvLLvvuvLLvLLvLLvuzLLvLLLvuzvLLuLLvLLvuzLLvLLuLvzvuLLLvzLLLvzuLLLzuvvLLuLLvLLvuzLLuLLvLLvuzvLLuLLzLuzLLLuzvuLLLvzLLzvLLLvzLLzvuvuLLuLvLLuLvuLLvLLvuvvu"
  ok := by rw [← fastPass_eq]; native_decide

def p038_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨1305670057984, 2336462209024⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLLuzvLLLzvuLLvLuuLLLuzLuLLvLLLzvzLLvLLvzuvLLuLLuLLuzvuvLLuLLLzvLLvuvuLLLzLvzLLLvzuLLzLuvLLLuzLLuvuLLvLLvzLLLvzuLLzLuuvLLzLvLLvuLLuLuvuv"
  ok := by rw [← fastPass_eq]; native_decide

def p039_0000 : Piece .b0 ⟨⟨687194767360, 824633720832⟩, ⟨1305670057984, 2336462209024⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLuzLLLuzvLLzLLzvuLLzLvLLzLvuvLLLvzLLzuLLvLLvuvuLLuLvLLvvLLvLuLLvvuvLLzLuLLuvLLvuLLuLvLLvuvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
