import Kernel.Proofs.PrepPciReady
import Kernel.Proofs.PrepNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.GrubBoot Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {g : Setup} {x : View} {p r : Pci} {s : GrubBoot.State} {Q : Post}

private theorem interrupt (cur : Cursor g x p s) (active : terminal s = false)
    (a b : Option AsyncSignal) (pending : (raiseCpuSignal a s.cpu).Current_Event = .NMI_Event) :
    ∃ t u, PrepPlan.Move g.e g.h a s t ∧ PrepPlan.Safe g.w g.l g.m t ∧
      PrepPlan.Move g.e g.h b t u ∧ Cursor g x p u ∧
      (b = none → u.cpu.Current_Event ≠ .NMI_Event) := by
  obtain ⟨t,u,enter,first,leave,last,hb,ctx,restored,clear⟩ :=
    PrepNmi.roundtrip g.env cur.ready.boundary cur.ready.safe cur.ready.ctx active a b pending
  exact ⟨t,u,enter,first,leave,cur.restore last hb ctx restored,clear⟩

theorem Block.port (op : Port) (pc : x.pc = op.ip) (args : op.Args x.regs)
    (ok : op.Allowed g.h p r) (cont : Block g (op.after g.h p x) r Q) :
    Block g x p Q := by
  intro s start
  have run : PrepJoin.Stage g.e g.h (PrepPlan.Safe g.w g.l g.m) s
      (Cursor g (op.after g.h p x) r) := by
    refine PrepJoin.Stage.interruptible (Cursor g x p) start (fun cur => cur.ready.safe) ?_ ?_
    · intro u cur a clear
      obtain ⟨t,move,out⟩ := cur.port op pc args ok a clear
      exact ⟨t,move,out.ready.safe,out⟩
    · intro u cur
      exact interrupt cur (Port.active (op := op) (cur.matchView.pc.trans pc))
  exact run.bind fun cur => cont cur

theorem Block.cpuid (q : PaQuery) (pc : x.pc = q.ip) (eax : x.regs[0].setWidth 32 = q.leaf)
    (cont : ∀ r, q.Valid r → Block g (q.after x r) p Q) :
    Block g x p Q := by
  intro s start
  have run : PrepJoin.Stage g.e g.h (PrepPlan.Safe g.w g.l g.m) s
      (fun t => ∃ r, q.Valid r ∧ Cursor g (q.after x r) p t) := by
    refine PrepJoin.Stage.interruptible (Cursor g x p) start (fun cur => cur.ready.safe) ?_ ?_
    · intro u cur a clear
      obtain ⟨t,move,r,valid,out⟩ := cur.cpuid q pc eax a clear
      exact ⟨t,move,out.ready.safe,r,valid,out⟩
    · intro u cur
      exact interrupt cur (q.active (cur.matchView.pc.trans pc))
  apply run.bind
  rintro t ⟨r,valid,out⟩
  exact cont r valid out

theorem Block.inl (pc : x.pc = 0x2074ea) (dx : x.regs[2].setWidth 16 = 0xcfc)
    (selected : p.selected = true)
    (cont : Block g {x with pc := 0x2074eb, regs := Vector.set x.regs 0 ((p.read g.h).toBitVec.setWidth 64)} p Q) :
    Block g x p Q :=
  Block.port .input pc dx ⟨selected,rfl⟩ cont

theorem Block.outl (port : UInt16) (value : UInt32) (pc : x.pc = 0x2074d9)
    (dx : x.regs[2].setWidth 16 = port.toBitVec) (eax : x.regs[0].setWidth 32 = value.toBitVec)
    (ok : transaction g.h p [] [⟨port,4,value⟩] = some r)
    (cont : Block g {x with pc := 0x2074da} r Q) : Block g x p Q :=
  Block.port (.output port value) pc ⟨dx,eax⟩ ok cont

theorem Block.outw (pc : x.pc = 0x2074d2) (dx : x.regs[2].setWidth 16 = 0xcfc)
    (ax : x.regs[0].setWidth 16 = 6)
    (cont : Block g {x with pc := 0x2074d4} (commandState 6) Q) :
    Block g x (commandState 0) Q :=
  Block.port .enable pc ⟨dx,ax⟩ ⟨rfl,rfl⟩ cont

end Kernel.Proofs.Direct.PrepPci
