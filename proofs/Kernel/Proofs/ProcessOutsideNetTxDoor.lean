import Kernel.Proofs.ProcessOutsideNetTxPlan
import Kernel.Proofs.VisitTxSendRing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.InodeReplay
open Direct.ProcessOutside.Send (CheckInodes Inodes)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.SlotModel.NetRun.Send
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant PhysicalPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

section
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c u d z root first : PlatformState} {j k h p t i l m : Nat} {o : StepObs}
  {f : ByteArray} {x : View}

theorem descriptorFrame (s : Descriptor.Step p w e sig k a c o) :
    Frame Inodes a.cpu.external c.cpu.external := by
  apply s.frame.mono
  intro q hq
  refine ⟨Direct.ProcessOutside.Send.input hq,?_⟩
  unfold Inodes Window at hq
  unfold Window
  omega

end

section
open Descriptor
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c u d z root first : PlatformState} {p j k l i h : Nat} {o : StepObs}
  {f : ByteArray} {x : View}

theorem visit (handler : KernelHandler w e sig)
    (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (out : Budget.Decided w e sig b j p h a i root f l first k c)
    (pc : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0) :
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalPlan VisitInvariant w e sig b (fun t u =>
      Pending w e sig b j p h t u ∧ PreBell w e sig b h p [] (view a) k c t u ∧
      Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) t u) k c := by
  obtain ⟨initial,caller⟩ := fromDecision start src out pc nz
  have path := paidPlan handler out.ready out.kernel (initial.marked.online initial.up).2
    pc caller nz out.idle.rank.words.tail
  refine ⟨18,by decide,(path.history.mapState
    (Q := CheckInodes (PhysicalTick VisitInvariant w e sig b)) initial (fun _ s old =>
      let step := old.next s
      ⟨⟨step.1,descriptorFrame s⟩,step.2⟩)).weaken ?_⟩
  rintro t u ⟨⟨span,_,done⟩,last⟩
  exact ⟨last,done,out.answer.trans (span.map fun _ _ _ _ _ s => s.answer)⟩

end

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c u d z root first : PlatformState} {j k h p t i l m : Nat} {o : StepObs}
  {f : ByteArray} {x : View}

theorem ring (handler : KernelHandler w e sig)
    (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (quiet : Quiet (obsWith e sig b) j i)
    (dec : Budget.Decided w e sig b j p h a i root f l first k c)
    (pc : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0)
    (pre : PreBell w e sig b h p [] (view a) k c t u)
    (pass : Descriptor.Pending w e sig b j p h t u)
    (answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) t u)
    (maps : NicBar.Tables u.cpu.external u.cpu.CR3) :
    Resume.PlanCost e sig (CheckInodes (PhysicalTick VisitInvariant w e sig b)) 1 t u
      (Published w e sig b j p h a f k c) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun n y => Span e sig (KernelInterruption w e sig) t u n y ∧
      HighCert.Ready w e y ∧ KernelState y ∧ Kept u y ∧ DataKept u y ∧
      Matches (view u) (view y) ∧ Descriptor.Pending w e sig b j p h n y ∧
      Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) n y)
    ⟨.zero _ _,pre.ready,pre.kernel,.refl _,.refl _,.refl _,pass,answer⟩ ?_ ?_
  · rintro n y _ _ ⟨pauses,rd,kd,kp,dk,mt,cur,hist⟩ blocked
    have hu : NicBar.SlotReady w e y := ⟨rd.toReady,kd.segments,maps.kept kp,cur.bar⟩
    let raised := raiseSignal (sig n) y
    have hx := hu.raise (sig n)
    have ready := rd.raise (sig n)
    have clear : ¬ Resume.Pending raised := fun r => blocked ⟨r,ready.free,ready.run.movss⟩
    have ip : y.cpu.RIP = 0x20959b := mt.pc.trans pre.issue.pc
    have reg : (view y).reg 1 = NicBar.ptr Reg.txSqDb := by
      rw [View.reg,mt.regs]
      exact pre.issue.rcx
    have atPc : raised.cpu.RIP = 0x20959b := (congrArg View.pc (view_raise (sig n) y)).trans ip
    have atReg : (view raised).reg 1 = NicBar.ptr Reg.txSqDb := by rw [view_raise]; exact reg
    obtain ⟨v,issue⟩ := NicBar.slot20959b.issue hx.live clear hx.maps hx.mem atPc atReg
    have edge : Edge e sig n y (complete e raised v).1 (complete e raised v).2 := issue.step.retire
    have done : NicBar.SlotRetirement w e sig 0x20959d Reg.txSqDb 0 n y
        (complete e raised v).1 (complete e raised v).2 :=
      ⟨hu,clear,⟨_,_,NicBar.slot20959b,ip,reg⟩,v,issue,rfl,rfl⟩
    have bell := issueAt pre pauses mt edge done
    have postedAt := posted start src quiet dec pc nz bell cur.live.request
    have door := doorAt bell
    obtain ⟨tick,fly⟩ := door.publish cur edge rd.aperture postedAt
    have ev : (complete e raised v).1.cpu.Current_Event = raised.cpu.Current_Event :=
      congrArg (·.Current_Event) issue.fixed
    exact ⟨_,_,edge,⟨tick,door.frame.mono fun _ hp => Direct.ProcessOutside.Send.input hp⟩,
      ⟨issue.highSlot ready (issue.readySlot hx),(kd.raise _).fixed issue.fixed,
      pre.kept.trans (kp.trans ((Kept.raise y _).trans (issue.keptSlot hx.live))),
      pre.data.trans (dk.trans ((DataKept.raise y _).trans (.fixed issue.fixed))),
      hist.snoc edge door.answer,n,y,_,rfl,bell,fly⟩,fun pending => ev.symm.trans pending⟩
  · rintro n y _ _ ⟨pauses,rd,kd,kp,dk,mt,cur,hist⟩ go
    have ip : y.cpu.RIP = 0x20959b := mt.pc.trans pre.issue.pc
    have text : inText y.cpu.RIP := ip.symm ▸ NicBar.slot20959b.text
    obtain ⟨mid,v,obs,r,irq⟩ := handler rd.toReady kd.segments text go
    obtain ⟨post,keep,res⟩ := (HighCert.phase irq).resume rd kd.segments
    have enter : Descriptor.Step p w e sig n y mid obs :=
      Descriptor.pauseStep rd.world ⟨.enter rd irq.start (HighCert.phase irq),.enter irq⟩
        (by rw [ip]; decide) ⟨fun _ => text,rd.masked⟩ (by unfold Registry.PC.skip; rw [ip]; decide)
    have leave : Descriptor.Step p w e sig (n+1) mid v r :=
      Descriptor.pauseStep rd.world ⟨.leave rd irq.start (HighCert.phase irq),.leave irq⟩
        (by rw [irq.trip.delivery.rip]; decide) (NanoTime.Sys.pauseLeaveControl irq)
        (by unfold Registry.PC.skip; rw [irq.trip.delivery.rip]; decide)
    obtain ⟨firstStep,between⟩ := cur.next enter
    obtain ⟨secondStep,after⟩ := between.next leave
    exact ⟨_,v,irq.trip.detour ⟨firstStep,descriptorFrame enter⟩ ⟨secondStep,descriptorFrame leave⟩,
      ⟨pauses.trans irq.kernelDetour.span,post,irq.kernel kd,kp.trans keep,dk.trans irq.data,
        mt.trans res.direct,after,(hist.snoc irq.trip.enter enter.answer).snoc
          irq.trip.leave leave.answer⟩,irq.consumes⟩

outside_tx [
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor.visit =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.InodeReplay.visit,
  Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.ring =>
    Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.InodeReplay.ring
] in Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.publish

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.InodeReplay
