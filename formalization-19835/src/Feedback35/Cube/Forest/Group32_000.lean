import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p256_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨274877906944, 1305670057984⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLzLLLvuLzuLLuzLLuLLuvLLvzLLLzvLLzLLzvuLLuzuLLvLLuuzv"
  ok := by rw [← fastPass_eq]; native_decide

def p257_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨274877906944, 1305670057984⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLzuLLzLLuLzuvLLuLLuvzLLzLLuLzuLLuLLuzLLLuvLLvzuvLLuLLuLLvuvzuLLuLLuvLLuLLzLLzuvuzLLuLzLLuLLuzvLLLuvLLuzLLvLLvuLLvLLvuzvuLLLuuLLLvuLLvLLLzvuuvzLLuLLLvuvLLvLLvuzLLuLvLLvLvuLLvLvLLvLvuzvLLuLLvLLvuvLLvLLvuzLLuLvLLuvLLuLvLLuvuLLLuvLvLLLuvLvuzvuLLLvuLLvLLvuuLLzLLzuLLzLLvLLvzuvLLvLzLLvLzuLLuLvLLLuvzLLuLvLLLuvzuvuvzuLLLuvLLzLLLzuvuLLuLzLLvLLvuLLuzvLLuLzLLLzvLLLzvuLLLvuzvuuzv"
  ok := by rw [← fastPass_eq]; native_decide

def p258_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨1305670057984, 2336462209024⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLvLzuLLuzLLLuvLLvzLLLuvLLLuvzuLLvLLLuvuzvLLvLzLLvLLvzuLLLvuzLLvLLvLLvuvLLvLLuLLuvvuLLLuvLLLLuvvuzLLLuvLLLLuvvuzvuLLuLLvLLLzvuvLLLvuLLLzvLLzLLvLzvuvuz"
  ok := by rw [← fastPass_eq]; native_decide

def p259_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨1305670057984, 2336462209024⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLvuLLuzLLvLLvuLLLvuzvLLvLLvuLLLuvLLuLLLzuvuvLLLvuLLvLLLuvuvzuLLuLLLvuvLLLvuLLvLLLzvuvuzLLLuuLLLuvLLLuvuvLLvLLLuvuzLLuLvLLvvLLuLvLLvvuLLLuvLLuLLuvuLLuvzvLLuLLvLLvuvLLLvuLLvLLvuvuLLvLLvuLLvvLLvLLvuLLvvuvLLuLLuvLLuLLuvuLLvLLvuLLuvLLvLLvuLLuvuvzuLLvLLLzvuLLzLLzvLLuLzLLuLzvuuLLvLzLLvLzuLLuLvLLLuvzLLuLvLLLuvzuvLLvLzLLuLvLLLuvzvLLLuvLLuzLLuLvLLLuvzvuuvzvLLLuvLLvLLuvuLLzLLzuLLzLLvLzuvLLvLLvuLLvLLvzLLzLLzvuvuvLLvLuLLLuvLLuuvLLvLLvuLLvLLvuvLLvLLvuLLvLuvuvuLLvLLLuvuLLuLLuvLLuLLvLLvuvuvLLuLLvLLvuvLLvLLvuLLvLLvuvLLuLLvLLvuvuvuzLLvLLLzvuLLzLLuLzvLLuLzLLuLLuzvuvLLLzvLLLzvuLLuLzLLLvuLLuzvLLvLzLLvLuLLvzvuvuzLLvLLvuLLvLLvuvLLvLLvuLLvLLvuvuLLvLLvuLLvvLLvLLvuLLuvuvLLvLLvuLLuLLuvvLLvLLvuLLvLLvuvuLLuLvLvLLuLvLvuvuLLLvuLLLvuvLLzLLzuLLvLLvuvuLLvLLvuLLuvLLvLLvuLLuvuvLLvLLvuLLvLLvuvLLvLLvuLLvLLvuvuLLvLLvuLLuvLLuLLuvLLuvuvuzLLuLzLLuLLuzvLLLvuLLuzLLLvuLLuzvuLLvLLvuLLuzLLuLvLLuLLuvzvLLvLLvuLLuzLLuLvLLuLLuvzvuvLLvLLvuLLuzLLvLLvuLLLvuzvLLvLLvuLLvLuzLLvLLvzLLvLzuvuLLvLLvuLLuzLLuLLuLvzvLLvLLvuLLuzLLuLLuzvuvuzvuLLzLLuLzvLLuLzLLLvuLzvuLLuLzLLvLLLzvuLLuzvLLLuvLLvzLLLzvLLzLLvLzvuLLvLLvuzvuuLLLvuLLvzLLuLLzLLzuvLLuLLuvzvLLvLLLzvuLLLvuzLLzLLzvLLzLLuLzvuLLvLLLzvuzvuLLzLLzvLLzLLuLzvuLLvLLLzvuzLLuLzLLuLLuzvLLuLLuzLLuLLuzvuLLzLLzvLLzLLuLzvuzvLLuLzLLuLLuzvLLuLLuzLLuLLuzvuLLLzvLLzLLuLzvuzLLuLLuzLLzLLzuvLLuLLuzLLzLLzuvuLLuLzLLuLLuzvLLuLLuzLLuLLuzvuzvuuvz"
  ok := by rw [← fastPass_eq]; native_decide

def p260_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨274877906944, 1305670057984⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLzLLzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p261_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨274877906944, 1305670057984⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLLvzLLLuvLLvzuLLvLzLLvLLvzuLLLzvLLLuLzvuLLuLLuvzuv"
  ok := by rw [← fastPass_eq]; native_decide

def p262_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨1305670057984, 2336462209024⟩, ⟨292057776128, 1318554959872⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLLuLzvLLzLLLvuLLuzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p263_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨1305670057984, 2336462209024⟩, ⟨1318554959872, 2345052143616⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLLzuvLLvzLLLzvLLzLLuLzvuLLvLLvuzuLLzLLuLzuLLvLzLLLvuLLvzuvLLuLLLzuvzLLuLzLLvLLvuLLLvuzvLLvLLvuLLuzLLLzvLLzLLzvuLLvLLvuzvuLLzLLuLzvLLzLLuLzvuzuv"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
