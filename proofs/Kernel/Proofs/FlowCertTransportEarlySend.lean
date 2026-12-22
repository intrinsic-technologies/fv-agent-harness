import Kernel.Proofs.FlowCertTransportEarlyFlow
import Kernel.Proofs.FlowCertTransportEarlySetup
import Kernel.Proofs.EntryRestoreStringSend

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Service Kernel.Proofs.Registry NicAdmin NicAdmin.Probe
open EntryRestore.Handoff (StringStep)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k : Nat} {b a : PlatformState}

theorem triggerKept {q : Probe} {pc next base : Addr} {reg : BitVec 5} {tag : Fin 32}
    (pre : Probe.AtTrigger w e sig q pc tag i b k a) (step : StringStep b a)
    (site : NicBar.At pc next reg base Reg.mmioRead (.reg 1))
    (he : EnvValid c6iMetalLayout e) (addr : (view a).reg reg = base) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 1 k a
      (fun j c => StringStep b c ∧ Probe.Sent w e sig q next tag i b j c) := by
  have send := Probe.issue (q := q) (sig := sig) (i := k) site he pre.ready pre.pc addr
    pre.dev pre.ptr pre.mark pre.ecx
  have plan := barPlan send pre.ready.cpu.world pre.ready.cpu.free
    (fun eq => site.notExec (pre.pc.symm.trans eq))
    (fun eq => Bar.firstNotRx site (pre.pc.symm.trans eq))
  apply (plan.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inr (.inr chk.logged.1))))).weaken
  exact fun post => ⟨step.trans post.1,pre.sent post.2⟩

theorem send_capsKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208cce)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 9 i b
      (fun j c => StringStep b c ∧ Sent w e sig (requestCaps b.cpu.external) 0x208cfe 15 i b j c) := by
  have cert := ProbeSetup.setupCaps (x := view b) ip
  have path := flow (i := i) (sig := sig) (setupPhase w .cold) he
    h.toReady idle h.dmaBacked cert.direction
  refine (path.history.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inl chk.logged.1)))).bind (m := 1) ?_
  rintro k a ⟨span,_,step,live,dev,back,y,done,mt,mem⟩
  have pre := Probe.prepare (q := requestCaps b.cpu.external) h idle ptr
    (span.map (fun _ _ _ _ _ chk => chk.logged.1.1)) live dev back done mt mem
  exact triggerKept pre step NicBar.ip208cfa he ((pre.regs 14 (by decide) (by decide)).trans base)

theorem send_statusKept (r : ResetPhase) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = r.device) (ip : b.cpu.RIP = 0x209c60)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 10 i b
      (fun j c => StringStep b c ∧ Sent w e sig (requestStatus r b.cpu.external) 0x209c90 3 i b j c) := by
  have cert := ProbeSetup.setupStatus (x := view b) r ip
  have path := flow (i := i) (sig := sig) (setupPhase w r) he
    h.toReady idle h.dmaBacked cert.direction
  refine (path.history.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr (.inl chk.logged.1)))).bind (m := 1) ?_
  rintro k a ⟨span,_,step,live,dev,back,y,⟨done,ax⟩,mt,mem⟩
  have pre := Probe.prepare (q := requestStatus r b.cpu.external) h idle ptr
    (span.map (fun _ _ _ _ _ chk => chk.logged.1.1)) live dev back done mt mem
  exact triggerKept pre step NicBar.ip209c8e he (by rw [View.reg,mt.regs]; exact ax)

end Kernel.Proofs.Direct.NetRun.Early
