import Kernel.Proofs.NicAdminWaitEntry
import Kernel.Proofs.EntryRestoreNicWaitExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.Service
open EntryRestore.Nic
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {a b c : PlatformState} {r : ResetPhase} {s ret p : Addr}

structure WaitSample (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (r : ResetPhase)
    (s ret : Addr) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209cea
  sp : (view c).regs[4] = s-72
  bp : (view c).regs[5] = s-8
  keep : Wait.Across b.cpu.GPR c.cpu.GPR
  saved : Wait.Saved s ret b.cpu.GPR c.cpu.external
  active : ∃ q : Probe, q.phase = r ∧ q.Active c
  sample : (c.cpu.GPR[1].setWidth 32 = (if r.device.resetting then 9 else 1) ∧
      c.nic.dev = r.device) ∨ c.cpu.GPR[1] = 0xffffffff
  frame : Frame (WaitKept w s) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem WaitStart.sample (start : WaitStart w e sig r s ret i b k a)
    (hs : Wait.Slot s) (out : Probe.Status w e sig r (s-96) k a j c) :
    WaitSample w e sig r s ret i b j c := by
  obtain ⟨path,pc,result⟩ := out
  refine ⟨path.ready,pc,(path.regs 4 (by decide) (by decide)).trans start.sp,
    (path.regs 5 (by decide) (by decide)).trans start.bp,?_,
    start.saved.frame hs (path.frame.mono fun _ hp => (wait_saved path.ready.cpu.world hs hp).2),
    ⟨Probe.requestStatus r a.cpu.external,rfl,path.active⟩,result,start.frame.trans (path.frame.mono ?_),
    start.silent.trans path.silent,start.boot.trans path.boot⟩
  · exact (start.keep.mono (by simp)).trans (path.regs.mono (by simp))
  · intro p hp
    refine ⟨hp.1,?_⟩
    have off := hp.2
    rcases hs with rfl|rfl <;> simp [Window] at off ⊢ <;> omega

theorem wait_sample (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (ReadCheck w e sig) i b (WaitSample w e sig r s ret i b) := by
  refine (wait_start (sig := sig) (i := i) he hs h ip sp back idle ptr nz).plan.bind ?_
  intro k a start
  have stack : (view a).regs[4] = s-96+24 := by
    rw [start.sp]
    rcases hs with rfl|rfl <;> decide
  have lo : 0x1220000 ≤ (s-96).toNat := by rcases hs with rfl|rfl <;> decide
  have hi : (s-96).toNat+24 ≤ 0x123fff8 := by rcases hs with rfl|rfl <;> decide
  have freq : NanoTime.mhz a.cpu.external ≠ 0 := by
    rw [wait_frequency h.cpu.world hs start.frame]; exact nz
  exact (Probe.probe_status (i := k) (sig := sig) r he lo hi start.ready start.idle
    start.pc stack start.ptr freq).weaken fun out => start.sample hs out

end Kernel.Proofs.Direct.NicAdmin
