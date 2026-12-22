import Kernel.Proofs.EntryRestoreStringTrigger
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.NicExecDirectionProbe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Service Kernel.Proofs.Registry NicAdmin NicAdmin.Probe
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

theorem send_caps (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = {}) (ip : b.cpu.RIP = 0x208cce)
    (base : b.cpu.GPR[14] = 0xa8000040)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 9 i b
      (fun j c => StringStep b c ∧ Sent w e sig (requestCaps b.cpu.external) 0x208cfe 15 i b j c) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Probe.setup_caps (x := view b) ip
  have path := flow (i := i) (sig := sig) (setupPhase w .cold) he
    h.toReady idle h.dmaBacked cert.direction
  refine (path.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inl chk.1),chk.2⟩)).bind (m := 1) ?_
  rintro k a ⟨span,_,step,live,dev,back,y,done,mt,mem⟩
  have pre := Probe.prepare (q := requestCaps b.cpu.external) h idle ptr
    (span.map (fun _ _ _ _ _ chk => chk.1.1)) live dev back done mt mem
  exact trigger pre step NicBar.ip208cfa he ((pre.regs 14 (by decide) (by decide)).trans base)

theorem send_status (r : ResetPhase) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = r.device) (ip : b.cpu.RIP = 0x209c60)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 10 i b
      (fun j c => StringStep b c ∧ Sent w e sig (requestStatus r b.cpu.external) 0x209c90 3 i b j c) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Probe.setup_status (x := view b) r ip
  have path := flow (i := i) (sig := sig) (setupPhase w r) he
    h.toReady idle h.dmaBacked cert.direction
  refine (path.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr (.inl chk.1),chk.2⟩)).bind (m := 1) ?_
  rintro k a ⟨span,_,step,live,dev,back,y,⟨done,ax⟩,mt,mem⟩
  have pre := Probe.prepare (q := requestStatus r b.cpu.external) h idle ptr
    (span.map (fun _ _ _ _ _ chk => chk.1.1)) live dev back done mt mem
  exact trigger pre step NicBar.ip209c8e he (by rw [View.reg,mt.regs]; exact ax)

end Kernel.Proofs.Direct.EntryRestore.Handoff.StringStep
