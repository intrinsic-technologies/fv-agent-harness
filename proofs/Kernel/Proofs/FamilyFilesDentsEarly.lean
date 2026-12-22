import Kernel.Proofs.FamilyFilesDentsReplay
import Kernel.Proofs.FamilyFilesDentsEnd
import Kernel.Proofs.VisitChmodBody
import Kernel.Proofs.FamilyFilesFstatPrepare

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b h : PlatformState} {i : Fin 16} {l : Nat}

theorem dentsSplit (pc : (view h).pc = 0x2043b0) (ae : AllowedEntry i (view h)) :
    (∃ cost r, 0 < cost ∧ r ≠ KernelObjects.Dispatch.kBlock ∧
      Framed.Proof cost (view h) (Spilled (view h).regs (view h).ram r)) ∨
    ((view h).regs[6].toNat < 32 ∧ Fcntl.Valid (fstatNumber h i) ∧
      memLoad (view h).ram (ofilePointer (fstatNumber h i) + 4) 32 = 2 ∧
      72 ≤ (view h).regs[1].toNat) := by
  by_cases small : (view h).regs[6].toNat < 32
  · by_cases slot : Fcntl.Valid (Fcntl.file (view h).ram i (view h).regs[6])
    · by_cases dir : memLoad (view h).ram (ofilePointer (fstatNumber h i) + 4) 32 = 2
      · by_cases space : 72 ≤ (view h).regs[1].toNat
        · exact .inr ⟨small,slot,dir,space⟩
        · exact .inl ⟨48,0xffffffffffffffea,by decide,by decide,AvoidCert.atPc pc
            (Framed.getdentsShort _ _ _ i ae.proc ae.sp ae.ret ae.cap small slot dir
              (Nat.lt_of_not_ge space))⟩
      · exact .inl ⟨45,0xffffffffffffffec,by decide,by decide,AvoidCert.atPc pc
          (Framed.getdentsNotDir _ _ _ i ae.proc ae.sp ae.ret ae.cap small slot dir)⟩
    · exact .inl ⟨36,0xfffffffffffffff7,by decide,by decide,AvoidCert.atPc pc
        (Framed.getdentsSlot _ _ _ i ae.proc ae.sp ae.ret ae.cap small slot)⟩
  · exact .inl ⟨32,0xfffffffffffffff7,by decide,by decide,AvoidCert.atPc pc
      (Framed.getdentsAbove _ _ _ i ae.proc ae.sp ae.ret ae.cap (Nat.le_of_not_gt small))⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
