import NativeForest.Shape
import Feedback35.Cube.ForestInterface
import Leaf35FastPass

namespace Feedback.Cube.New35.Forest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def p280_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLvLuLLuvLLuLvuLLvLLvuLLuvLLuLvuzLLLvzLLzvLLLvzLvuLLvLLvuvLLzLvLLzLvuLLvLuvuzLLvLLvuLLvLLvuzLLuLvLLuLvuzvLLvLLvuLLvLLvuzLLvLLvuLLvLLvuzvLLzLvLLvuLLuvLLvLuLvuLLvLLvuvzuLLuLLuzLLLuzvLLvLLuzLLLuzvuLLzLLzuLLuLLvzvLLuLLuzLLuLLuzvuzLLzLvLLvuLLLvzLLzvLLzLLzvuzvLLLuzLLzvLLzLLzvuLLuLLuzLLLuzvLLLuzLLzvuzLLvLLvuLLzLvLLzLvuzvuLLuLLvLLvuzLLLvzvLLuLLvLLvuzLLLuzvuvLLzLLzvLLvuLLzLLzvLLLzvuzLLuLLzLvLLzLvuzvLLvLuLLvLLvuzLLLvLLvuzvuLLuLLuzLLzvLLLuzLLuvuvuz"
  ok := by rw [← fastPass_eq]; native_decide

def p281_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvzLLuLvzLLvLLvzLLvzvLLuLvLLvzLLvLLvzvLLuLLuvLLvvzuLLzLvLLzLvuLLvLLvuuLLuLLuvLLuLLuvuvz"
  ok := by rw [← fastPass_eq]; native_decide

def p282_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuvLLuLLuvzLLvLLvzuLLuLvLLvuLLvLuuLLvLuLLuuvzLLuLLuzLLLuzvLLzLLzvuLLuLvLLvuvLLLzvLLvuLLvLuvuz"
  ok := by rw [← fastPass_eq]; native_decide

def p283_0000 : Piece .b4 ⟨⟨2061584302080, 2645699854336⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLvLLvuLLvLLvuzLLLvzLLzuvLLLuvLLLuvuLLvLLvuvzLLvLLvuLLvLuuLLuLLuvLLuLLuvuvz"
  ok := by rw [← fastPass_eq]; native_decide

def p284_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨2336462209024, 3367254360064⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLuzLLzLLzuvLLuLLuzLLzLLzuvuLLzLLuLzvLLuLzLLuLLuzvuzLLvLLvzLLLvzvLLvLLvzLLLvzvuLLzLLvLzvLLzLLzuLLvLzvuzvLLzLLzuLLuLLuzvLLuLLuzLLLuzvzLLzLLzuLLuLLuzvLLzLLzLuvzuLLuLLuzLLzvLLLuzLLzvuLLzLLzuLLvLzvLLuLzLLzvuzvuLLLzvLLzLLzvuLLvLLvuzLLzLLzvLLzLLzvuLLLzvLLzLLzvuzvLLzLLzvLLzLLuLzvuLLLzvLLLzvuzLLuLzLLuvLLzLLLzuvuLLzLLzvLLzLLzvuzvuzLLzLvLLzLvuLLvLLvzLLzvLLvLLvzLLzvuzLLvLLuLvzvLLvLzLLvLLvzvLLvLzLLvLLvzvuLLzLLzuLLvLzLLvLzuvzLLzLvLLzLvuLLvLLLuvzLLvLLLuvzuLLLvzLLzuvzvzLLzLvLLvuLLLvzLLzvLLzLvuzLLuLLvLLvuzvLLvLzLLvLLvzvLLvLzLLLvzvuLLzLLvLzvLLuLLvLzvuzLLzLvLLzLvuLLvLLvzLLzvLLvLLvzLLzvuzvzuvLLuLLzvLLuLLuvzLLzLLzvLLuLLuvzuLLzLLzvLLzLLzvuLLzLLzvLLzLLzvuzvLLvLLvuLLLzvLLvuzLLvLLvuLLzLLzvLLvuzvuLLzLLzvLLzLLuvuLLzLLzuLLzLLzuvzLLuLLzvLLzLLzvzLLuLLzvLLzLLuvzuvLLLuvLLLzvzLLvLLvzuLLuLLzvLLuLLuvzLLzLLzvLLuLLzvzuvuzLLvLLvuLLzLvLLzLvuzLLuLLvLuzvLLuLLzLvLLvuzLLLuzvuLLzLLzvLLzLLzvuLLzLLvLzvLLzLLzvuzLLvLLvuLLLvzLLzvLLzLLzvuzvLLzLLzvLLzLvuLLzLLzvLLzLLzvuzLLvLLvuLLzLvLLzLvuzvuzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p285_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨2336462209024, 3367254360064⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLLvzLLzvLLLvzLvuLLuLvLLzLLzuLLuvzLLLvzvLLvLLuLLuvzLLLvzvuzLLvLLzLvzLLvLLvzuvLLzLvLLzLvuLLuLLvLLvuzLLLvzvLLuLLvLuzLLzvuzLLuLvLLvLLvuzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p286_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨3367254360064, 4398046511104⟩, ⟨2345052143616, 3371549327360⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLuLLvLuzLLuLLvLLvuzvLLzLLLuzvuLLvLLvzLLLvzuLLvLLvuLLvLLvuzvLLzLLzuLLuLLuzvuzLLLvLLvuzLLzvLLLuzLLzvuLLvLLvuLLLzvLLvuzLLuLLvLLvuzvLLuLLvLuzLLLvLuzvuzvLLzLLzvLLvuLLuLLzvLLLvzuzLLzLvLLzLvuLLLuzLLLuzvLLzLLzvuzvu"
  ok := by rw [← fastPass_eq]; native_decide

def p287_0000 : Piece .b4 ⟨⟨2645699854336, 3229815406592⟩, ⟨3367254360064, 4398046511104⟩, ⟨3371549327360, 4398046511104⟩⟩ where
  tree := Feedback.Cube.NativeForest.shape "LLzLvLLvuLLLuzLLzvLLzLvuzLLvLLvuLLvLLvuzvLLvLuLLzLvLLvuzLLvLLvzLLLvzuvu"
  ok := by rw [← fastPass_eq]; native_decide

end Feedback.Cube.New35.Forest
