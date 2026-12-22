import Kernel.Proofs.HighCopyIngressNetRxRefill
import Kernel.Proofs.FamilyVmRxCopyHistory
import Kernel.Proofs.DmaRunBellActive
import Kernel.Proofs.RunServicePublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.RunService (Reading Active Posted Counters Resident)
open Direct.RunIngress.RxCopy (RingTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion}

inductive RxBellTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (h : Nat) (pkt : RxCompletion) (live : List RxCompletion) : Check where
  | issue {i : Nat} {a c : PlatformState} {o : StepObs} :
      a.cpu.RIP = 0x20988d → Reading e sig b h pkt live i a →
      Posted a.cpu.external (h+32) pkt.id → (((view a).reg 1).setWidth 32).toNat = (h+33)%65536 →
      NicBar.SlotRetirement w e sig 0x20988f Reg.rxSqDb 1 i a c o →
      RxBellTick w e sig b h pkt live i a c o
  | enter {i : Nat} {a d c : PlatformState} {o r : StepObs} :
      a.cpu.RIP = 0x20988d → KernelPause w e sig i a d c o r →
      RxBellTick w e sig b h pkt live i a d o
  | leave {i : Nat} {a d c : PlatformState} {o r : StepObs} :
      a.cpu.RIP = 0x20988d → KernelPause w e sig i a d c o r →
      RxBellTick w e sig b h pkt live (i+1) d c r

theorem RxBellTick.kernel (s : RxBellTick w e sig b h pkt live i a c o) :
    NicBar.KernelChecked w e sig i a c o := by
  cases s with
  | issue _ _ _ _ done => exact .inr ⟨_,_,_,done⟩
  | enter _ p => exact .inl (.enter p)
  | leave _ p => exact .inl (.leave p)

theorem RxBellTick.ring (s : RxBellTick w e sig b h pkt live i a c o)
    (edge : Edge e sig i a c o) : RingTick e sig b i a c o := by
  refine ⟨edge,?_⟩
  cases s with
  | issue _ head posted word done =>
    obtain ⟨tail,run⟩ := head
    obtain ⟨t,issue,eq,_⟩ := done.bus
    exact .inr ⟨t,((view a).reg 1).setWidth 32,h,pkt,live ++ tail,issue.step,eq,
      Option.some.inj (issue.step.ram.symm.trans done.ram),word,posted,run⟩
  | enter _ p => exact .inl (.interrupt (.enter p.toPause) p.enterReplays)
  | leave _ p => exact .inl (.interrupt (.leave p.toPause) p.leaveReplays)

theorem RxBellTick.frame (s : RxBellTick w e sig b h pkt live i a c o) (hw : valid w) :
    Frame Direct.Inputs a.cpu.external c.cpu.external := by
  cases s with
  | issue _ _ _ _ done =>
    exact done.frame.mono fun p hp => NicBar.regionOutside hw p (.inl (.inr (.inr hp)))
  | enter _ p =>
    exact (KernelInterruption.enter p).stable.mono fun _ => Inputs.stable hw
  | leave _ p =>
    exact (KernelInterruption.leave p).stable.mono fun _ => Inputs.stable hw

theorem rxDoorbellPlan (handler : KernelHandler w e sig)
    (cut : RxBellCut w e sig b h pkt live a i c)
    (maps : NicBar.Tables c.cpu.external c.cpu.CR3) (mem : NicBar.Backed c.cpu.external) :
    Resume.PlanCost e sig (RxBellTick w e sig b h pkt live) 1 i c (fun j d =>
      NicBar.KernelResult w e sig 0x20988f Reg.rxSqDb 1 i c j d ∧
      Active e sig b (h+1) live j d ∧ Counters d.cpu.external (h+1) ∧
      Resident e sig b (h+1) j d) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k u => Span e sig (KernelInterruption w e sig) i c k u ∧
      HighCert.Ready w e u ∧ KernelState u ∧ Kept c u ∧ DataKept c u ∧
      Matches (view c) (view u) ∧ Frame (Resume.StableByte w) c.cpu.external u.cpu.external)
    ⟨.zero _ _,cut.ready,cut.kernel,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k u _ _ ⟨pauses,rd,kd,kp,dk,mt,fr⟩ blocked
    have hu : NicBar.SlotReady w e u := ⟨rd.toReady,kd.segments,maps.kept kp,
      mem.through cut.ready.world pauses (fun _ _ _ _ irq => irq.live)⟩
    let x := raiseSignal (sig k) u
    have hx := hu.raise (sig k)
    have raised := rd.raise (sig k)
    have clear : ¬ Resume.Pending x := fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have ip : u.cpu.RIP = 0x20988d := mt.pc.trans cut.pc
    have reg : (view u).reg 2 = NicBar.ptr Reg.rxSqDb := by
      rw [View.reg,mt.regs]
      exact cut.ptr
    have atPc : x.cpu.RIP = 0x20988d := (congrArg View.pc (view_raise (sig k) u)).trans ip
    have atReg : (view x).reg 2 = NicBar.ptr Reg.rxSqDb := by rw [view_raise]; exact reg
    obtain ⟨t,issue⟩ := NicBar.slot20988d.issue hx.live clear hx.maps hx.mem atPc atReg
    have edge : Edge e sig k u (complete e x t).1 (complete e x t).2 := issue.step.retire
    have done : NicBar.SlotRetirement w e sig 0x20988f Reg.rxSqDb 1 k u
        (complete e x t).1 (complete e x t).2 :=
      ⟨hu,clear,⟨_,_,NicBar.slot20988d,ip,reg⟩,t,issue,rfl,rfl⟩
    have same : Matches (view c) (view x) := by rw [view_raise]; exact mt
    have ev : (complete e x t).1.cpu.Current_Event = x.cpu.Current_Event :=
      congrArg (·.Current_Event) issue.fixed
    have post := issue.readySlot hx
    have result : NicBar.KernelResult w e sig 0x20988f Reg.rxSqDb 1 i c (k+1) (complete e x t).1 :=
      ⟨issue.highSlot raised post,(kd.raise _).fixed issue.fixed,
       kp.trans ((Kept.raise u _).trans (issue.keptSlot hx.live)),
       dk.trans ((DataKept.raise u _).trans (.fixed issue.fixed)),post.maps,post.mem,
       issue.raw.pc,issue.raw.regs.trans same.regs,issue.raw.flags.trans same.flags,
       k,u,_,rfl,pauses,mt,fr,edge,done⟩
    obtain ⟨active,sq,_⟩ := cut.reading.pauses
      (pauses.map fun _ _ _ _ _ s => ⟨s.interruption,s.replays⟩)
    have desc := cut.posted.frame fun r hr => sq _ (NicBar.rxByte _ r hr)
    have value : (((view u).reg 1).setWidth 32).toNat = (h+33)%65536 := by
      rw [View.reg,mt.regs]
      exact cut.word
    have next := (RunService.kernel_bell result).repost cut.reading cut.word cut.posted
    have words := cut.counts.slotResult result.slotResult
    exact ⟨_,_,edge,.issue ip active desc value done,⟨result,next,words,next.resident words⟩,
      fun pending => ev.symm.trans pending⟩
  · rintro k u _ _ ⟨pauses,rd,kd,kp,dk,mt,fr⟩ go
    have ip : u.cpu.RIP = 0x20988d := mt.pc.trans cut.pc
    obtain ⟨d,v,o,r,p⟩ := handler rd.toReady kd.segments (ip.symm ▸ NicBar.slot20988d.text) go
    obtain ⟨post,keep,res⟩ := (HighCert.phase p).resume rd kd.segments
    exact ⟨_,v,p.trip.detour (.enter ip p) (.leave ip p),
      ⟨pauses.trans p.kernelDetour.span,post,p.kernel kd,kp.trans keep,dk.trans p.data,
        mt.trans res.direct,fr.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
