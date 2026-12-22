import Kernel.Proofs.NicAdminWaitSample
import Kernel.Proofs.PrefixPlanBasic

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

omit [Kernel.Proofs.NetworkConfig] in
theorem waitTable {p : Addr} (hp : BootPT.area p) : Inputs p := by
  grind [Direct.Inputs]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k n : Nat}
  {a b c : PlatformState} {r : ResetPhase} {s ret ax : Addr}

structure WaitReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (r : ResetPhase)
    (s ret : Addr) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = ret
  sp : (view c).regs[4] = s+8
  regs : KeepsRegs [0,1,2,4,6,7] b.cpu.GPR c.cpu.GPR
  active : ∃ q : Probe, q.phase = r ∧ q.Active c
  success : c.cpu.GPR[0].setWidth 32 ≠ 0 → c.nic.dev = r.device
  frame : Frame (WaitKept w s) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem WaitSample.finish (sample : WaitSample w e sig r s ret i b k a)
    (he : EnvValid c6iMetalLayout e)
    (cert : NicExec.GuardCert n (view a) (Wait.Returned s ret b.cpu.GPR ax (view a)))
    (ok : ax.setWidth 32 ≠ 0 → a.nic.dev = r.device) :
    Resume.PlanCost e sig (ReadCheck w e sig) n k a (WaitReturn w e sig r s ret i b) := by
  have path := NicExec.followGuard (sig := sig) (i := k) he sample.ready.toReady cert
  refine (path.history.map (Q := ReadCheck w e sig) (fun _ _ _ _ _ chk => .inl chk)).weaken ?_
  rintro j c ⟨span,_,live,y,out,mt,fr⟩
  rw [out.ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1)
  obtain ⟨q,phase,act⟩ := sample.active
  obtain ⟨after,stable,hist⟩ := act.quiet_span quiet
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable sample.ready.cpu.world (waitTable hp)
  have eq : c.cpu.GPR = y.regs := mt.regs
  refine ⟨ready_quiet sample.ready live quiet boot,mt.pc.trans out.pc,by rw [mt.regs,out.sp],
    by rw [eq]; exact out.keep,⟨q,phase,after⟩,?_,
    sample.frame.trans (fr.mono fun _ hp => hp.1.1.1),sample.silent.trans hist,
    sample.boot.trans (act.bootSpan quiet)⟩
  rw [phase] at stable
  intro nonzero
  rw [eq,out.ax] at nonzero
  exact stable (ok nonzero)

def Expected (r : ResetPhase) (rs : Regs) :=
  (if r.device.resetting then 9 else 1 : BitVec 32) &&& rs[7].setWidth 32 = rs[6].setWidth 32

theorem WaitSample.exit (sample : WaitSample w e sig r s ret i b k a)
    (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (low : ret.toNat < 2^30) (args : Expected r b.cpu.GPR) :
    Resume.Plan e sig (ReadCheck w e sig) k a (WaitReturn w e sig r s ret i b) := by
  rcases sample.sample with ⟨value,ready⟩|dead
  · have live : (view a).regs[1].setWidth 32 ≠ 0xffffffff := by
      change a.cpu.GPR[1].setWidth 32 ≠ 0xffffffff
      rw [value]
      split <;> decide
    have bits : (view a).regs[1].setWidth 32 &&& b.cpu.GPR[7].setWidth 32 =
        b.cpu.GPR[6].setWidth 32 := by
      change a.cpu.GPR[1].setWidth 32 &&& _ = _
      rw [value]
      exact args
    exact (sample.finish he (Wait.success (x := view a) hs low sample.pc sample.sp
      sample.bp sample.saved sample.keep live bits) (fun _ => ready)).plan
  · have sentinel : (view a).regs[1].setWidth 32 = 0xffffffff := by
      change a.cpu.GPR[1].setWidth 32 = 0xffffffff
      rw [dead]; rfl
    exact (sample.finish he (Wait.failure (x := view a) hs low sample.pc sample.sp
      sample.saved sample.keep sentinel) (fun bad => False.elim (bad rfl))).plan

theorem wait_status (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (low : ret.toNat < 2^30)
    (args : Expected r b.cpu.GPR) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (ReadCheck w e sig) i b (WaitReturn w e sig r s ret i b) :=
  (wait_sample he hs h ip sp back idle ptr nz).bind fun sample => sample.exit he hs low args

abbrev StopReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) :=
  WaitReturn w e sig .resetting 0x123fe68 0x209471 i b

end Kernel.Proofs.Direct.NicAdmin
