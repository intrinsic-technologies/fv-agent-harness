import Kernel.Proofs.NicExecCommandHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {m n : Ram}

theorem Returned.advance (q : Returned w e sig sp ptr dst ret h i x j y)
    (hb : Booted pin w e b) (p : Cursor w e sig b t regs start h i x)
    (fr : Frame (CallerByte w) x.cpu.external y.cpu.external)
    (ax : y.cpu.GPR[0].setWidth 32 ≠ 0) :
    Cursor w e sig b t regs start (h+1) j y ∧ payload h y.cpu.external := by
  have f := fixed fr
  obtain ⟨trail,hist⟩ := p.trail.advance hb p.caller.tx p.caller.mac q.path q.quietTx q.events f
  obtain ⟨saved,counters,off⟩ := outer fr hb.1 p.caller.saved p.caller.counters p.caller.off
  obtain ⟨rx,cq⟩ := q.ingress p.caller.rx p.caller.zero
  obtain ⟨state,dev,data⟩ := q.success ax
  have reply := p.caller.report.read (q.path.map fun _ _ _ _ _ u => u.1) q.call.ready f
  have caller : Queue.AtCaller w e sig b t regs (h+1) j y :=
    ⟨q.call.ready,reply,p.caller.files.nic hb.1 f,p.caller.ramfs.nic hb.1 f,
      trail.pre.before,q.call.strings.ready p.caller.strings,hist.tx,hist.mac,rx,cq,
      state,q.watch.admin,q.watch.aenq,q.call.tail,off,saved,counters⟩
  refine ⟨⟨caller,trail,q.marks,dev,?_⟩,data⟩
  intro le
  by_cases paid : h = 4
  · exact q.watch.credit paid
  · exact q.credits.trans (p.credit (by omega))

end Kernel.Proofs.Direct.NicExec.Admin
