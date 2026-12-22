import Kernel.Proofs.ColdGuardPagingNicPC
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.NicAdminPollRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {pc : Addr} {q : Probe}

theorem fixed_loadPC {code : List UInt8} {len bits : Nat} {dst : BitVec 5}
    {disp : BitVec 32} {addr : Addr}
    (site : LoadSite pc (load code len bits dst (.abs none 0 disp)))
    (hd : disp.signExtend 64 = addr) (safe : Inside FlowCert.Dma addr (bits/8))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + BitVec.ofNat 64 len) dst i b j c ∧
      ∃ m : Ram, (view c).reg dst = (memLoad m addr bits).setWidth 64 ∧
        (memLoad m 0x1600000 16 = q.id → c.nic.dev = q.phase.device) ∧
        (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device ∧
          NicBar.Response m q.id.toNat q.off q.value)) := by
  have guard : Inside FlowCert.Dma (disp.signExtend 64) (bits/8) := hd.symm ▸ safe
  have path := site.planPC (sig := sig) (i := i) he h.toReady h.dmaBacked ip guard no
  refine (path.map (Q := PC.protect (ReadCheck w e sig)) (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).weaken ?_
  intro j c out
  have fields := StringStep.load out (fun _ _ => rfl)
  obtain ⟨k,x,obs,rfl,pauses,mt,_,wit⟩ := out.last
  obtain ⟨pre,fwd,hist⟩ := act.quiet_span (pauses.map (fun _ _ _ _ _ irq => irq.quiet))
  obtain ⟨post,hit,keep,silent⟩ := pre.sample wit
  have rip : c.cpu.RIP = pc + BitVec.ofNat 64 len :=
    wit.result.pc.trans (congrArg (fun ip : Addr => ip + BitVec.ofNat 64 len) wit.ip)
  have regs : (view c).regs = (view x).put dst
      ((memLoad x.cpu.external (disp.signExtend 64) bits).setWidth 64) := wit.result.regs
  rw [hd,View.put,mt.regs] at regs
  refine ⟨fields,⟨ready_load h out,rip,?_,post,out.frame,hist.snoc wit.edge silent,
    (act.bootSpan (pauses.map (fun _ _ _ _ _ irq => irq.quiet))).snoc wit.edge (pre.bootSample wit)⟩,
    x.cpu.external,?_,hit,fun done => ⟨keep (fwd done),pre.poll.done (fwd done)⟩⟩
  · change KeepsRegs [dst.toNat] (view b).regs (view c).regs
    rw [regs]
    intro r hr different
    simp at different
    simp [Ne.symm different]
  · rw [View.reg,regs]
    simp

theorem id_loadPC (site : LoadSite pc (read16 0 (.abs none 0 0x1600000)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 8) 0 i b j c ∧
      (c.cpu.GPR[0].setWidth 16 = q.id → c.nic.dev = q.phase.device)) := by
  refine (fixed_loadPC (i := i) (sig := sig) site (addr := 0x1600000) (by decide)
    marker_inside he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,hit,_⟩
  refine ⟨fields,out,fun eq => hit ?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = q.id at eq
  rw [reg] at eq
  simpa using eq

theorem offset_loadPC (site : LoadSite pc (read16 0 (.abs none 0 0x1600002)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 8) 0 i b j c ∧ c.nic.dev = q.phase.device ∧
      c.cpu.GPR[0].setWidth 16 = BitVec.ofNat 16 q.off) := by
  have safe : Inside FlowCert.Dma 0x1600002 2 := response_inside.sub 2 2 (by decide)
  refine (fixed_loadPC (i := i) (sig := sig) site (addr := 0x1600002) (by decide)
    safe he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨fields,out,dev,?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = _
  rw [reg,reply.loads.2.1]
  simp

theorem data_loadPC {r : BitVec 3} (site : LoadSite pc (load32 r (.abs none 0 0x1600004)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 7) (gprNumber 0 0 r) i b j c ∧ c.nic.dev = q.phase.device ∧
      ((view c).reg (gprNumber 0 0 r)).setWidth 32 = BitVec.ofNat 32 q.value) := by
  have safe : Inside FlowCert.Dma 0x1600004 4 := response_inside.sub 4 4 (by decide)
  refine (fixed_loadPC (i := i) (sig := sig) site (addr := 0x1600004) (by decide)
    safe he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨fields,out,dev,?_⟩
  rw [reg,reply.loads.2.2]
  simp

end Kernel.Proofs.Direct.NicAdmin.Probe
