import Kernel.Proofs.ProcessFilesWriteLeafBlocks
import Kernel.Proofs.ProcessFilesWriteLeafMap
import Kernel.Proofs.ProcessFilesWriteLeafSelect

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees
open SlotModel.DwordCompare.Write (Source kbuf count fileIndex filePos)
open ProcessView.Files (Inode contents size)
set_option autoImplicit false

def payload (m : Ram) (len : Nat) : List UInt8 :=
  List.ofFn fun k : Fin len => ramReadByte m (kbuf + bump k.val)

def Splice : Report := fun x o v y z =>
  Change x.ram z.ram ∧
  (0 ≤ v.toInt → v.toNat ≤ count x.regs[1] ∧ (v = 0 → x.regs[1] = 0)) ∧
  (Blocks x.ram → ∀ u : Inode,
    let pos := (filePos x.ram o).toNat
    contents z.ram u =
      if u.val = fileIndex x o ∧ 0 < v.toInt then
        (contents x.ram u).take pos ++ List.replicate (pos - size x.ram u) 0 ++
          payload y.ram v.toNat ++ (contents x.ram u).drop (pos+v.toNat)
      else contents x.ram u)

def SpliceBody : Prop :=
  ∀ {w : InitialWorld} {i : Fin 16} {s ret : Addr} {x : View},
    valid w → ∀ C : Prop, Source w i s ret x → ∀ o, Body w C i s ret x o Splice

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
