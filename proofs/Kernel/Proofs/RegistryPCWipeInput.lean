import Kernel.Proofs.RegistryPCWipePost
import Kernel.Proofs.LoaderBoundaryColdScrub
import Kernel.Proofs.ConsoleRunScrubCaller

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.KeyHandoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model z a b c : PlatformState} {s i j k : Nat}

def Launched (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (up : Bool) (z : PlatformState) (i : Nat) (a : PlatformState) :
    Resume.Post := fun k c => ∃ j b, WipeReturned w e sig i a j b ∧
      DmaRun.BootDevice e sig model up j b ∧ Scheduled w e sig model up j b ∧
      Span e sig (FirstStep w e sig) j b k c ∧ FirstLaunch w e sig model up j b k c ∧
      Frame (consoleKeep w) z.cpu.external b.cpu.external ∧ FsRun.RuntimeTables w c.cpu.external

theorem prepared (hb : Booted pin w e model)
    (input : LoaderBoundary.ScrubInput w e sig model s z up i a)
    (seg : UserInstr.Segments z.cpu) (past : Console.PreUser (traceWith e sig model) s)
    (logs : Journals e sig model s) (sys : UserState.System z.cpu)
    (dbg : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig model up s z) :
    WipeCaller w e sig model up i a ∧ a.cpu.RIP = 0x208c49 ∧
      UserState.System a.cpu ∧ a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 ∧
      DmaRun.BootDevice e sig model up i a := by
  obtain ⟨_,_,install⟩ := input.install
  have fields := install.fields
  have caller : WipeCaller w e sig model up i a :=
    ⟨install.done.ready,install.done.root,fields.2.segments seg,install.state,
      install.preUser past,input.service,install.done.pages,install.online,
      input.initial,input.before,install.journals logs,install.done.sp install.head,
      install.done.ret install.head⟩
  have ctl : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [fields.2.debugctl,dbg]
  exact ⟨caller,install.done.pc,fields.1 sys,ctl,install.device hb dev⟩

theorem fromScrubInput (hb : Booted pin w e model)
    (input : LoaderBoundary.ScrubInput w e sig model s z up i a)
    (seg : UserInstr.Segments z.cpu) (past : Console.PreUser (traceWith e sig model) s)
    (logs : Journals e sig model s) (sys : UserState.System z.cpu)
    (dbg : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig model up s z) :
    Resume.PlanCost e sig (Assembly.Tick w e sig model) 249 i a
      (BootPair.FirstVisit (Launched w e sig model up z i a)) := by
  obtain ⟨caller,pc,system,ctl,io⟩ := prepared hb input seg past logs sys dbg dev
  apply (launch hb caller pc input.tables system ctl io).weaken
  rintro k c ⟨slot,j,b,done,io,sched,path,entry⟩
  exact ⟨slot,j,b,done,io,sched,path,entry,keep done input.frame,files done entry input.files⟩

end Kernel.Proofs.Registry.Wipe
