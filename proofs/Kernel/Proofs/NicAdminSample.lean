import Kernel.Proofs.NicAdminProbeSchedule
import Kernel.Proofs.NicAdminLoad16
import Kernel.Proofs.NicAdminLoadSites
import Kernel.Proofs.RunMacAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {a b c : PlatformState} {o : StepObs} {pc next : Addr} {q : Probe}

theorem ReadCheck.issued (edge : Edge e sig i b c o) (h : ReadCheck w e sig i b c o) :
    RunMac.Issued e sig i b c o := by
  rcases h with quiet|flow|poll|bar
  · exact .quiet quiet
  · exact ⟨.flow flow,(flow_cpu edge flow.1).2⟩
  · exact .poll poll
  · exact .bar bar

theorem ReadCheck.advance (cur : RunMac.Cursor w e sig a i b) (hw : valid w)
    (path : Span e sig (ReadCheck w e sig) i b j c)
    (sil : Span e sig Silent i b j c) : RunMac.Cursor w e sig a j c :=
  cur.through hw (path.map fun _ _ _ _ edge chk => issued edge chk) sil

namespace Probe

omit [Kernel.Proofs.NetworkConfig] in
theorem response_inside : Inside FlowCert.Dma 0x1600000 8 := by
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  change 0x1600000 ≤ p.toNat at lo
  change p.toNat < 0x1600008 at hi
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

structure Loaded (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (q : Probe) (next : Addr) (dst : BitVec 5) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = next
  regs : KeepsRegs [dst.toNat] b.cpu.GPR c.cpu.GPR
  active : q.Active c
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem fixed_load {code : List UInt8} {len bits : Nat} {dst : BitVec 5}
    {disp : BitVec 32} {addr : Addr}
    (site : LoadSite pc (load code len bits dst (.abs none 0 disp)))
    (hd : disp.signExtend 64 = addr) (safe : Inside FlowCert.Dma addr (bits/8))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) :
    Resume.PlanCost e sig (ReadCheck w e sig) 1 i b (fun j c =>
      Loaded w e sig q (pc + BitVec.ofNat 64 len) dst i b j c ∧
      ∃ m : Ram, (view c).reg dst = (memLoad m addr bits).setWidth 64 ∧
        (memLoad m 0x1600000 16 = q.id → c.nic.dev = q.phase.device) ∧
        (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device ∧
          NicBar.Response m q.id.toNat q.off q.value)) := by
  have guard : Inside FlowCert.Dma (disp.signExtend 64) (bits/8) := hd.symm ▸ safe
  have path := site.plan (sig := sig) (i := i) he h.toReady h.dmaBacked ip guard
  refine (path.map (Q := ReadCheck w e sig) (fun _ _ _ _ _ chk => .inr (.inr (.inl chk)))).weaken ?_
  intro j c out
  obtain ⟨k,x,obs,rfl,pauses,mt,_,wit⟩ := out.last
  obtain ⟨pre,fwd,hist⟩ := act.quiet_span (pauses.map (fun _ _ _ _ _ irq => irq.quiet))
  obtain ⟨post,hit,keep,silent⟩ := pre.sample wit
  have rip : c.cpu.RIP = pc + BitVec.ofNat 64 len :=
    wit.result.pc.trans (congrArg (fun ip : Addr => ip + BitVec.ofNat 64 len) wit.ip)
  have regs : (view c).regs = (view x).put dst
      ((memLoad x.cpu.external (disp.signExtend 64) bits).setWidth 64) := wit.result.regs
  rw [hd,View.put,mt.regs] at regs
  refine ⟨⟨ready_load h out,rip,?_,post,out.frame,hist.snoc wit.edge silent,
    (act.bootSpan (pauses.map (fun _ _ _ _ _ irq => irq.quiet))).snoc wit.edge (pre.bootSample wit)⟩,
    x.cpu.external,?_,hit,fun done => ⟨keep (fwd done),pre.poll.done (fwd done)⟩⟩
  · change KeepsRegs [dst.toNat] (view b).regs (view c).regs
    rw [regs]
    intro r hr different
    simp at different
    simp [Ne.symm different]
  · rw [View.reg,regs]
    simp

theorem id_load (site : LoadSite pc (read16 0 (.abs none 0 0x1600000)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) :
    Resume.PlanCost e sig (ReadCheck w e sig) 1 i b (fun j c =>
      Loaded w e sig q (pc + 8) 0 i b j c ∧
      (c.cpu.GPR[0].setWidth 16 = q.id → c.nic.dev = q.phase.device)) := by
  refine (fixed_load (i := i) (sig := sig) site (addr := 0x1600000) (by decide)
    marker_inside he h act ip).weaken ?_
  rintro j c ⟨out,m,reg,hit,_⟩
  refine ⟨out,fun eq => hit ?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = q.id at eq
  rw [reg] at eq
  simpa using eq

theorem offset_load (site : LoadSite pc (read16 0 (.abs none 0 0x1600002)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (ReadCheck w e sig) 1 i b (fun j c =>
      Loaded w e sig q (pc + 8) 0 i b j c ∧ c.nic.dev = q.phase.device ∧
      c.cpu.GPR[0].setWidth 16 = BitVec.ofNat 16 q.off) := by
  have safe : Inside FlowCert.Dma 0x1600002 2 := response_inside.sub 2 2 (by decide)
  refine (fixed_load (i := i) (sig := sig) site (addr := 0x1600002) (by decide)
    safe he h act ip).weaken ?_
  rintro j c ⟨out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨out,dev,?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = _
  rw [reg,reply.loads.2.1]
  simp

theorem data_load {r : BitVec 3} (site : LoadSite pc (load32 r (.abs none 0 0x1600004)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (done : b.nic.dev = q.phase.device) :
    Resume.PlanCost e sig (ReadCheck w e sig) 1 i b (fun j c =>
      Loaded w e sig q (pc + 7) (gprNumber 0 0 r) i b j c ∧ c.nic.dev = q.phase.device ∧
      ((view c).reg (gprNumber 0 0 r)).setWidth 32 = BitVec.ofNat 32 q.value) := by
  have safe : Inside FlowCert.Dma 0x1600004 4 := response_inside.sub 4 4 (by decide)
  refine (fixed_load (i := i) (sig := sig) site (addr := 0x1600004) (by decide)
    safe he h act ip).weaken ?_
  rintro j c ⟨out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨out,dev,?_⟩
  rw [reg,reply.loads.2.2]
  simp

end Probe
end Kernel.Proofs.Direct.NicAdmin
