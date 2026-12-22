import Kernel.Proofs.NicAdminResetPlan
import Kernel.Proofs.EgressRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {i j : Nat} {o : StepObs} {pc next : Addr}

theorem Quiet.noTx (h : Quiet w e sig i b c o) : EgressRun.QuietTx i b c o := by
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  simp only [h.tracked.quiet.2.2,List.filter_nil]

theorem unpostedThrough (path : Span e sig (Quiet w e sig) i b j c)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (idle : EgressRun.Unposted b.nic.dev) :
    EgressRun.Unposted c.nic.dev := by
  refine (path.fold (fun _ a => a.nic.cfg.dma = c6iMetalLayout.nicDma ∧ EgressRun.Unposted a.nic.dev)
    ⟨dma,idle⟩ ?_).2
  rintro k a z obs ⟨cfg,pre⟩ edge q
  have raised := (raised_fields (sig k) a).1
  have cfg' : (raiseSignal (sig k) a).nic.cfg.dma = c6iMetalLayout.nicDma := by rw [raised,cfg]
  have none : EgressRun.Unposted (raiseSignal (sig k) a).nic.dev := by rw [raised]; exact pre
  refine ⟨by rw [q.tracked.cfg,cfg],?_⟩
  have skip := q.noTx
  obtain ⟨t,_,rfl,rfl⟩ := retired_iff.mp edge
  exact (none.retire e t cfg' skip).1

structure ResetWrite (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  issued : NicBar.Result w e sig next Reg.devCtl (.imm 1) i b j c
  reset : c.nic.dev = {resetting := true}
  rearmed : Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external
  frame : Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external
  noTx : Span e sig EgressRun.QuietTx i b j c

theorem resetCommand (site : NicBar.At pc next 3 0xa8000054 Reg.devCtl (.imm 1))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (ip : b.cpu.RIP = pc)
    (base : b.cpu.GPR[3] = 0xa8000054) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 1 i b (ResetWrite w e sig next i b) := by
  refine (site.plan (sig := sig) (i := i) he h ip base).weaken ?_
  intro j c result
  obtain ⟨k,a,o,rfl,path,_,_,edge,ret⟩ := result.last
  have quiet : Span e sig (Quiet w e sig) i b k a := path.map fun _ _ _ _ _ u => u.quiet
  have kept := unpostedThrough quiet h.dma idle
  have step : o.mmioWrites = [⟨Reg.devCtl,1⟩] := ret.trigger (by decide)
  have pending : (raiseSignal (sig k) a).nic.dev.ctrl.txPending = [] := by
    rw [(raised_fields (sig k) a).1]
    exact kept.2.1
  obtain ⟨reset,rearm,_⟩ := NicAdmin.begin_reset edge ret.ram pending step
  refine ⟨result,reset,rearm,NicAdmin.bar_frame result,?_⟩
  refine (quiet.map (Q := EgressRun.QuietTx) fun _ _ _ _ _ q => q.noTx).snoc edge ?_
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  simp only [step]
  rfl

theorem stopProgram (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (ip : b.cpu.RIP = 0x20944e)
    (base : b.cpu.GPR[3] = 0xa8000054) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 3 i b (fun j c =>
      NicBar.Ready w e c ∧ c.cpu.RIP = 0x209462 ∧ c.cpu.GPR = b.cpu.GPR ∧
      c.nic.dev = {resetting := true} ∧
      regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000 ∧
      Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external ∧
      ∃ k a, ResetWrite w e sig 0x209454 i b k a ∧
        NicAdmin.ResetPost w e sig .resetting 0x209462 k a j c) := by
  refine (resetCommand (sig := sig) (i := i) NicBar.ip20944e he h idle ip base).bind (m := 2) ?_
  intro k a first
  have bx : a.cpu.GPR[3] = 0xa8000054 := by rw [first.issued.regs,base]
  refine (NicAdmin.stop_program (sig := sig) (i := k) he first.issued.ready first.reset
    first.issued.pc bx).weaken ?_
  intro j c out
  exact ⟨out.ready,out.pc,out.regs.trans first.issued.regs,out.dev,out.address,
    first.frame.trans out.frame,k,a,first,out⟩

theorem stopRetry (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (ip : b.cpu.RIP = 0x209475)
    (base : b.cpu.GPR[3] = 0xa8000054) :
    Resume.PlanCost e sig (NicBar.Checked w e sig) 1 i b
      (ResetWrite w e sig 0x20947b i b) :=
  resetCommand NicBar.ip209475 he h idle ip base

end Kernel.Proofs.Direct.NicExec
