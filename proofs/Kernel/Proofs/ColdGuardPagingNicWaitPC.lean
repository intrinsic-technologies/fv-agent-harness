import Kernel.Proofs.ColdGuardPagingNicExchangePC
import Kernel.Proofs.ColdGuardPagingNicWaitExitPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open LoaderBoundary Kernel.Proofs.Checked.Ena Kernel.Proofs.Direct.Service
open EntryRestore.Nic
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {r : ResetPhase} {s ret : Addr}

theorem wait_samplePC (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ WaitSample w e sig r s ret i b j c) := by
  refine (wait_startPC (sig := sig) (i := i) he hs h ip sp back idle ptr nz).plan.bind ?_
  rintro k a ⟨first,start⟩
  have stack : (view a).regs[4] = s-96+24 := by
    rw [start.sp]
    rcases hs with rfl|rfl <;> decide
  have lo : 0x1220000 ≤ (s-96).toNat := by rcases hs with rfl|rfl <;> decide
  have hi : (s-96).toNat+24 ≤ 0x123fff8 := by rcases hs with rfl|rfl <;> decide
  have freq : NanoTime.mhz a.cpu.external ≠ 0 := by
    rw [wait_frequency h.cpu.world hs start.frame]; exact nz
  exact (Probe.probe_statusPC (i := k) (sig := sig) r he lo hi start.ready start.idle
    start.pc stack start.ptr freq).weaken fun out => ⟨first.trans out.1,start.sample hs out.2⟩

theorem wait_statusPC (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (low : ret.toNat < 2^30)
    (args : Expected r b.cpu.GPR) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ WaitReturn w e sig r s ret i b j c) :=
  (wait_samplePC he hs h ip sp back idle ptr nz).bind fun sample =>
    (sample.2.exitPC he hs low args).weaken fun out => ⟨sample.1.trans out.1,out.2⟩

end Kernel.Proofs.Direct.NicAdmin
