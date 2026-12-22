import Kernel.Proofs.ProcessFilesReadByte
import Kernel.Proofs.ProcessFilesReadSites

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Files
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem storedOffStack {d : Write} (safe : InStack d.journal) (m : Ram) :
    Frame (fun q => ¬ KStack q) m (d.ram m) := by
  cases d with
  | none => exact .refl _
  | @store n a v =>
    intro q hq
    apply memStore_getElem?_of_ne
    intro i hi eq
    exact hq (safe q (storedByte v i) ((BusMemory.entry_iff a q v _).mpr ⟨i,hi,eq,rfl⟩))

theorem SCertU.frameOffStack {n : Nat} {x : View} {Q : View → Prop}
    (h : SCertU n x Q) :
    SCertU n x (fun y => Q y ∧ Frame (fun q => ¬ KStack q) x.ram y.ram) := by
  induction h with
  | done ok => exact .done ⟨ok,.refl _⟩
  | @issue _ x _ _ op site pc guard safe tameStep _ ih =>
    refine .issue site pc guard safe tameStep fun sample => (ih sample).bind (m := 0) ?_
    rintro y ⟨ok,rest⟩
    exact .done ⟨ok,(storedOffStack (safe sample) x.ram).trans rest⟩
end Kernel.Proofs.Direct.SlotModel.StackCopy.Files

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
open SlotModel.SysRead
open SlotModel.StackCopy (KStack)
open SlotModel.StackCopy.Files (SCertU)
open Direct.PrepCopy.Pipe (buf)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {x y z r : View} {s ret : Addr} {i : Fin 16} {o : Fin 128}

theorem bufferArgs (h : Caller s ret x) (st : Stack s)
    (src : SlotModel.FsRun.Read.Source w x (inode x.ram o))
    (g : FileReady s ret o x y) (call : FileCall s o y z)
    (got : FetchedFile s o x z r)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned i) :
    SCertU 5 r (fun t => FileBuffer i s ret o x t ∧ BufferData x o t.ram) := by
  have setup := Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.FetchedFile.args got h st g call arg
  refine setup.frameOffStack.bind (m := 0) ?_
  rintro t ⟨post,fr⟩
  refine .done ⟨post,?_⟩
  intro j hj
  have small := actual_le x o
  have base : buf.toNat = 0x629980 := rfl
  have off : ¬ KStack (buf + bump j) := by
    unfold KStack bump
    rw [addr_sum _ _ (by omega)]
    omega
  exact (fr _ off).trans (fetchedData st src g call got j hj)

end Kernel.Proofs.Direct.ProcessFiles
