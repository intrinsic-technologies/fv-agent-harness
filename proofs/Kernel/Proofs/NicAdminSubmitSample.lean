import Kernel.Proofs.NicAdminSubmitHeader
import Kernel.Proofs.ColdGuardPagingNicPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {s a dst ret p : Addr} {i j k h : Nat} {cmd : ByteArray}

theorem PollAt.loadOwner (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e50) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 1 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧ y.cpu.RIP = 0x209e55 ∧
      y.cpu.GPR[14] = x.cpu.GPR[14] ∧
      ((view y).regs[0] ≠ 0 → DmaRun.Answer h y.nic.dev y.cpu.external)) := by
  have addr : (view x).ea (.sib 12 none 0 .none) 5 = bump (slot h) + 3 := by
    change (view x).regs[12] + (0 : Addr) = _
    exact (BitVec.add_zero ((view x).regs[12])).trans pre.addr
  have guard : Inside FlowCert.Dma ((view x).ea (.sib 12 none 0 .none) 5) 1 := by
    rw [addr]
    exact (DmaRun.acq_inside h 3 1 (by decide)).mono DmaRun.acq_dma
  have plan := ip209e50.planPC (i := i) (sig := sig) he pre.ready.toReady
    pre.ready.dmaBacked pc guard (by decide)
  apply (plan.map (Q := PC.protect (PollEdge w e sig))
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

theorem PollAt.sample (pre : PollAt w e s a dst ret h b x)
    (he : EnvValid c6iMetalLayout e) (pc : x.cpu.RIP = 0x209e50) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 4 i x (fun _ y =>
      PollAt w e s a dst ret h b y ∧
      ((y.cpu.RIP = 0x209e7d ∧ DmaRun.Answer h y.nic.dev y.cpu.external) ∨
       (y.cpu.RIP = 0x209e5c ∧ y.cpu.GPR[14] = x.cpu.GPR[14]))) := by
  refine (pre.loadOwner he pc).bind (m := 3) ?_
  rintro k z ⟨cur,ip,left,hit⟩
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.testOwner (x := view z) ip cur.owner
  have plan := StringStep.guarded (i := k) (sig := sig) he cur.ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩)).weaken
  rintro j y ⟨path,_,str,live,u,done,mt,fr⟩
  have regs : y.cpu.GPR = u.regs := mt.regs
  rw [done.ram] at fr
  refine ⟨cur.ordinary path str live (by rw [regs]; exact done.keep.mono (by simp)) fr,?_⟩
  rcases done.path with ⟨ok,ne⟩ | retry
  · have poll := path.map (Q := PollEdge w e sig) fun _ _ _ _ _ q => .inl q.1
    exact .inl ⟨mt.pc.trans ok,((hit ne).through cur.polling.dma (pollSpan cur.polling.dma poll)
      cur.polling.ready).1⟩
  · exact .inr ⟨mt.pc.trans retry,by rw [regs]; exact (done.keep 14 (by decide) (by decide)).trans left⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
