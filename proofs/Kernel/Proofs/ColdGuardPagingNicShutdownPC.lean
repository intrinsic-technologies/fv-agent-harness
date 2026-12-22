import Kernel.Proofs.ColdGuardPagingNicWaitPC
import Kernel.Proofs.NicExecDirectionFinish
import Kernel.Proofs.NicExecDirectionSilent
import Kernel.Proofs.NicExecDirectionWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b : PlatformState} {i : Nat} {r : Regs}

theorem reportOfflineBootTrace (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (saved : Saved r b.cpu.external)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (PC.protect (ShutdownStep w e sig)) i b
      (fun l d => StringStep b d ∧ AtReport w e sig b₀ b r false (failureCode (view b)) l d ∧
        d.nic.dev = NicAdmin.ResetPhase.resetting.device ∧
        BootThroughReset w e sig i b l d) := by
  have stop := (toWaitBootPC (sig := sig) (i := i) he h pre.idle pc sp down).plan
  refine (stop.map (Q := PC.protect (ShutdownStep w e sig))
    (fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩)).bind ?_
  rintro j a ⟨enterDF,start,path⟩
  have args : NicAdmin.Expected .resetting a.cpu.GPR := by
    unfold NicAdmin.Expected
    rw [start.di,start.si]
    decide
  have wait : Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) j a
      (fun k c => StringStep a c ∧ NicAdmin.StopReturn w e sig j a k c) :=
    NicAdmin.wait_statusPC (i := j) (sig := sig) he (.inl rfl) start.ready start.pc start.sp
      start.ret (by decide) args start.reset start.response (start.frequency nz)
  refine (wait.map (Q := PC.protect (ShutdownStep w e sig))
    (fun _ _ _ _ _ q => ⟨.inr q.1,q.2⟩)).bind ?_
  rintro k c ⟨waitDF,out⟩
  exact start.finishShutdownBoot out he hb pre saved bound path (enterDF.trans waitDF)

theorem reportOfflineTrace (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (saved : Saved r b.cpu.external)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (PC.protect (ShutdownStep w e sig)) i b
      (fun l d => StringStep b d ∧ AtReport w e sig b₀ b r false (failureCode (view b)) l d ∧
        d.nic.dev = NicAdmin.ResetPhase.resetting.device ∧
        ThroughReset w e sig i b l d) := by
  apply (reportOfflineBootTrace he hb pre h pc sp down nz saved bound).weaken
  rintro _ _ ⟨step,out,reset,path⟩
  exact ⟨step,out,reset,path.toThroughReset⟩

end Kernel.Proofs.Direct.NicExec
