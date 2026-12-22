import Kernel.Proofs.ProcessSetupMkdirCopyProof
import Kernel.Proofs.ProcessFilesReplay

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees.Transport
open Kernel.Spec.Execution (SignalSchedule)
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.Direct.ProcessSetup
open Kernel.Proofs.Direct.ProcessFiles.Ordinary (Cost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k : Nat} {s ret : Addr} {x y : View}

theorem copyBody (call : Called x s y) (st : Stack s)
    (target : memLoad x.ram (s+184) 64 = ret)
    (caller : x.regs[7] = proc lm 1) (buf : Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram 1)
    (back : UserRun.SlotBacked x.ram 1) (arg : x.regs[6] = 0x10002c0d0)
    (src : Source x.ram) : ∃ n, FileCopy w n y (BinCopied x s ret) := by
  have c := call.args st caller buf layout tree back
  have off : ∀ l, l < y.regs[1].toNat → ¬ StackCopy.PhysKeep (y.regs[6] + bump l) := by
    intro l hl
    rw [call.count] at hl
    rw [call.buf]
    exact pathOff buf l hl
  obtain ⟨n,_,run⟩ := StackCopy.UserCopy.Str.copyFile (P := fun _ => True)
    (w := w) (C := True) (K := StackCopy.PhysKeep) (D := fun _ => False) (J := fun _ _ => False)
    c (fun _ => by decide) (fun _ h hs => StackCopy.PhysKeep.stack_off hs h) off
  exact ⟨n,run.weaken fun _ post => copyBin call st target caller buf layout tree back arg src post⟩

variable [Kernel.Proofs.NetworkConfig]

theorem copyPlan (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (seg : KernelState a) (pc : (view a).pc = 0x203f10) (sp : (view a).regs[4] = s+184)
    (st : Stack s) (target : memLoad (view a).ram (s+184) 64 = ret)
    (caller : (view a).regs[7] = proc lm 1) (buf : Buffer (view a).regs[2])
    (layout : Direct.UserMap.LayoutWords (view a).ram) (tree : UserState.Tree (view a).ram 1)
    (back : UserRun.SlotBacked (view a).ram 1) (arg : (view a).regs[6] = 0x10002c0d0)
    (src : Source (view a).ram) :
    ∃ m, Cost e sig (CopyTickS w e sig) (17+m) k a
      (fun _ => HighCert.KernelResult (fun _ => False) w e a (BinCopied (view a) s ret)) := by
  apply CopyGuard.Caller.bindVariable (copyFollowBefore (k := k) handler ready seg
    (.refl _) (.refl _) (entryBefore pc sp st))
  rintro j b ⟨rd,ks,keep,data,y,called,same,stable⟩
  obtain ⟨l,run⟩ := copyBody (w := w) called st target caller buf layout tree back arg src
  refine ⟨l,CopyGuard.Caller.PlanCost.weaken (copyFollowBefore (k := j) handler rd ks same stable run) ?_⟩
  rintro _ _ ⟨rd',ks',keep',data',post⟩
  exact ⟨rd',ks',keep.trans keep',data.trans data',post⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Installer
