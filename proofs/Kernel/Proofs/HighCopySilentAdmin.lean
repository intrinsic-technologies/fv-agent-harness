import Kernel.Proofs.HighCopySilentLoad
import Kernel.Proofs.HighCopyAdminRead
import Kernel.Proofs.NicAdminSubmitSample

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress.Silent
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry FlowCert NicAdmin
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

section
open NicAdmin.Probe
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b : PlatformState} {pc : Addr} {q : Probe}

theorem statusWord {code : List UInt8} {len bits : Nat} {dst : BitVec 5}
    {disp : BitVec 32} {addr : Addr}
    (site : LoadSite pc (NicAdmin.load code len bits dst (.abs none 0 disp)))
    (low : addr.toNat + bits/8 ≤ 0x1605000) (hd : disp.signExtend 64 = addr) (safe : Inside FlowCert.Dma addr (bits/8))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    PlanCost w e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + BitVec.ofNat 64 len) dst i b j c ∧
      ∃ m : Ram, (view c).reg dst = (memLoad m addr bits).setWidth 64 ∧
        (memLoad m 0x1600000 16 = q.id → c.nic.dev = q.phase.device) ∧
        (b.nic.dev = q.phase.device → c.nic.dev = q.phase.device ∧
          NicBar.Response m q.id.toNat q.off q.value)) := by
  have guard : Inside FlowCert.Dma (disp.signExtend 64) (bits/8) := hd.symm ▸ safe
  have visible : Inside (fun p => ¬ Excluded p) (disp.signExtend 64) (bits/8) := by
    rw [hd]
    refine ⟨safe.1,safe.2.1,?_⟩
    intro p lo hi
    have dma := safe.2.2 p lo hi
    exact publicByte dma.1 (by omega) (.inl (by omega))
  have path := Checked.NicAdmin.LoadSite.planPC (sig := sig) (i := i) site he h.toReady h.dmaBacked ip
    ⟨guard,Reads.load (v := view b) (code := code) (len := len) (bits := bits) (dst := dst)
      (am := .abs none 0 disp) visible⟩ no
  refine (projectCost w (Q := PC.protect (ReadCheck w e sig)) path (fun _ _ _ _ _ chk => ⟨.inr (.inr (.inl chk.1)),chk.2⟩)).weaken ?_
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

theorem Checked.NicAdmin.Probe.id_loadPC (site : LoadSite pc (read16 0 (.abs none 0 0x1600000)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    PlanCost w e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 8) 0 i b j c ∧
      (c.cpu.GPR[0].setWidth 16 = q.id → c.nic.dev = q.phase.device)) := by
  refine (statusWord (i := i) (sig := sig) site (addr := 0x1600000) (by decide) (by decide)
    marker_inside he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,hit,_⟩
  refine ⟨fields,out,fun eq => hit ?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = q.id at eq
  rw [reg] at eq
  simpa using eq

theorem Checked.NicAdmin.Probe.offset_loadPC (site : LoadSite pc (read16 0 (.abs none 0 0x1600002)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) (done : b.nic.dev = q.phase.device) :
    PlanCost w e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 8) 0 i b j c ∧ c.nic.dev = q.phase.device ∧
      c.cpu.GPR[0].setWidth 16 = BitVec.ofNat 16 q.off) := by
  have safe : Inside FlowCert.Dma 0x1600002 2 := response_inside.sub 2 2 (by decide)
  refine (statusWord (i := i) (sig := sig) site (addr := 0x1600002) (by decide) (by decide)
    safe he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨fields,out,dev,?_⟩
  change ((view c).reg (gprNumber 0 0 0)).setWidth 16 = _
  rw [reg,reply.loads.2.1]
  simp

theorem Checked.NicAdmin.Probe.data_loadPC {r : BitVec 3} (site : LoadSite pc (load32 r (.abs none 0 0x1600004)))
    (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b) (act : q.Active b)
    (ip : b.cpu.RIP = pc) (no : pc ≠ KernelLinkMap.pinned.execCloexecPc) (done : b.nic.dev = q.phase.device) :
    PlanCost w e sig (PC.protect (ReadCheck w e sig)) 1 i b (fun j c =>
      StringStep b c ∧ Loaded w e sig q (pc + 7) (gprNumber 0 0 r) i b j c ∧ c.nic.dev = q.phase.device ∧
      ((view c).reg (gprNumber 0 0 r)).setWidth 32 = BitVec.ofNat 32 q.value) := by
  have safe : Inside FlowCert.Dma 0x1600004 4 := response_inside.sub 4 4 (by decide)
  refine (statusWord (i := i) (sig := sig) site (addr := 0x1600004) (by decide) (by decide)
    safe he h act ip no).weaken ?_
  rintro j c ⟨fields,out,m,reg,_,complete⟩
  obtain ⟨dev,reply⟩ := complete done
  refine ⟨fields,out,dev,?_⟩
  rw [reg,reply.loads.2.2]
  simp

end

section
open NicAdmin.Submit
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {s a dst ret p : Addr} {i j k h : Nat} {cmd : ByteArray}

theorem Checked.NicAdmin.Submit.PollAt.loadOwner (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e50) :
    PlanCost w e sig (PC.protect (PollEdge w e sig)) 1 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧ y.cpu.RIP = 0x209e55 ∧
      y.cpu.GPR[14] = x.cpu.GPR[14] ∧
      ((view y).regs[0] ≠ 0 → DmaRun.Answer h y.nic.dev y.cpu.external)) := by
  have addr : (view x).ea (.sib 12 none 0 .none) 5 = bump (slot h) + 3 := by
    change (view x).regs[12] + (0 : Addr) = _
    exact (BitVec.add_zero ((view x).regs[12])).trans pre.addr
  have guard : Inside FlowCert.Dma ((view x).ea (.sib 12 none 0 .none) 5) 1 := by
    rw [addr]
    exact (DmaRun.acq_inside h 3 1 (by decide)).mono DmaRun.acq_dma
  have visible : Inside (fun p => ¬ Excluded p) ((view x).ea (.sib 12 none 0 .none) 5) 1 := by
    rw [addr]
    exact (DmaRun.acq_inside h 3 1 (by decide)).mono acqPublic
  have plan := Checked.NicAdmin.LoadSite.planPC (i := i) (sig := sig) ip209e50 he pre.ready.toReady
    pre.ready.dmaBacked pc ⟨guard,Reads.load visible⟩ (by decide)
  apply (projectCost w (Q := PC.protect (PollEdge w e sig)) plan
    (fun _ _ _ _ _ u => ⟨.inr u.1,u.2⟩)).weaken
  intro j y out
  obtain ⟨poll,hit⟩ := sampleOwner pre.polling out addr
  obtain ⟨k,d,o,_,_,mt,_,wit⟩ := out.last
  have regs : (view y).regs = Vector.set (view d).regs 0
      ((memLoad d.cpu.external ((view d).ea (.sib 12 none 0 .none) 5) 8).setWidth 64) :=
    wit.result.regs
  rw [mt.regs] at regs
  have keep : KeepsRegs [0] x.cpu.GPR y.cpu.GPR := by
    change KeepsRegs [0] (view x).regs (view y).regs
    rw [regs]
    intro r hr ne
    simp at ne
    simp [Ne.symm ne]
  exact ⟨pre.advance (ready_load pre.ready out) (StringStep.load out (fun _ _ => rfl)) poll
      (keep.mono (by simp)) (out.frame.mono fun _ hp => hp.1),
    wit.result.pc.trans (congrArg (fun ip : Addr => ip + 5) wit.ip),
    keep 14 (by decide) (by decide),hit⟩

end

section
open NicAdmin.Submit NicAdmin.Submit.Reply
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc next s dst : Addr} {h n i j : Nat}
  {r : BitVec 5} {disp : BitVec 32} {am : AddrMode} {code : List UInt8}

theorem Checked.NicAdmin.Submit.Reply.read (site : LoadSite pc (NicAdmin.load code 8 64 r (address disp)))
    (no : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (delta : disp.signExtend 64 = 0x1000 + bump n) (bound : n+8 ≤ 64)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (ip : x.cpu.RIP = pc) (hh : h < 13) (ax : x.cpu.GPR[0] = bump (h*64))
    (di : x.cpu.GPR[7] = 0x1601000) :
    PlanCost w e sig (PC.protect (PollEdge w e sig)) 1 i x
      (fun _ => Read w e h n r (pc+8) x) := by
  have addr := acqAddress hh ax di delta
  have guard : Inside FlowCert.Dma ((view x).ea (address disp) 8) 8 := by
    rw [addr]
    exact (DmaRun.acq_inside h n 8 bound).mono DmaRun.acq_dma
  have visible : Inside (fun p => ¬ Excluded p) ((view x).ea (address disp) 8) 8 := by
    rw [addr]
    exact (DmaRun.acq_inside h n 8 bound).mono acqPublic
  have path := Checked.NicAdmin.LoadSite.planPC (sig := sig) (i := i) site he ready.toReady
    ready.dmaBacked ip ⟨guard,Reads.load visible⟩ no
  exact (projectCost w (Q := PC.protect (PollEdge w e sig)) path
    (fun _ _ _ _ _ chk => ⟨.inr chk.1,chk.2⟩)).weaken fun out =>
      readResult ready ans poll out addr bound
end

end Kernel.Proofs.Direct.RunIngress.Silent
