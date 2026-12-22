import Kernel.Proofs.NicAdminAttrConfig
import Kernel.Proofs.FlowCertTransportEarlyHost
import Kernel.Proofs.NetRunLoad

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin NicAdmin.Attr.Config NicExec
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

early_guard_full Kernel.Proofs.Direct.NicAdmin.Attr.Config.guard
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Config.publish

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

theorem configPrepareKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e a)
    (ip : a.cpu.RIP = 0x209a3d) (sp : a.cpu.GPR[4] = 0x123fd60) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 48 i a (fun _ => Prepared w e a) := by
  have cert := Local.Kernel.Proofs.Direct.NicAdmin.Attr.Config.guard (x := view a) ip sp ready.cpu.code
  apply (pcHistory (guarded (i := i) (sig := sig) he ready.toReady cert.direction)).weaken
  rintro j c ⟨path,_,str,live,z,⟨u,pre,done⟩,mt,fr⟩
  rw [done.ram] at fr
  have fixed : Frame (kept w) a.cpu.external c.cpu.external :=
    pre.frameInstalled.trans (fr.mono fun _ hp => hp.1)
  have endReady := ready_quiet ready live
    (path.map (Q := Quiet w e sig) fun _ _ _ _ _ q => q.1.1)
    (fixed.mono fun _ => kept.table ready.cpu.world)
  have reg : c.cpu.GPR = z.regs := mt.regs
  refine ⟨endReady,mt.pc.trans done.pc,by rw [reg,done.ax],?_,?_,fixed,str⟩
  · rw [reg]
    exact pre.keep.trans (done.keep.mono (by simp))
  · exact (template pre ready.cpu.code).frame
      (fr.mono (by
        intro p hp
        apply Inputs.stable ready.cpu.world
        exact Inputs.bss (by unfold Window at hp; unfold inBSS; omega)))

theorem configPublishedKept (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e a)
    (ip : a.cpu.RIP = 0x209a84) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 1 i a (fun _ => Published w e a) := by
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.Attr.Config.publish (x := view a) ip
  apply (pcHistory (guarded (i := i) (sig := sig) he ready.toReady cert.direction)).weaken
  rintro j c ⟨path,_,str,live,z,⟨pc,regs,ram⟩,mt,fr⟩
  rw [ram] at fr
  have fixed : Frame (offResult w) a.cpu.external c.cpu.external :=
    (Frame.afterWrite a.cpu.external 0x62a9dc 6#32 (Frame.refl _) (by decide)
      (P := offResult w) (fun _ hp lo hi => hp.2 ⟨lo,hi⟩)).trans (fr.mono fun _ hp => hp.1)
  have endReady := ready_quiet ready live
    (path.map (Q := Quiet w e sig) fun _ _ _ _ _ q => q.1.1)
    (fixed.mono (by
      intro p hp
      refine ⟨Inputs.stable ready.cpu.world (Inputs.tables hp),?_⟩
      unfold BootPT.area at hp
      unfold Window
      omega))
  refine ⟨endReady,mt.pc.trans pc,mt.regs.trans regs,fixed,?_,str⟩
  have area : Inside (Resume.StableByte w) 0x62a9dc 4 :=
    NicAdmin.Attr.Validate.bootSafe.mono (fun _ => Inputs.stable ready.cpu.world)
  exact (fr.load (n := 32) area).trans (read_back _ _ 6#32 rfl (by decide))

end Kernel.Proofs.Direct.NetRun.Early
