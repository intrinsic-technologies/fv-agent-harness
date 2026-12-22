import Kernel.Proofs.UserCopyNetRxGuard
import Kernel.Proofs.UserCopyPhysicalLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.NetRun.DeferredTx (Retained)
open Direct.RunGuardCold.Cost (bindVariable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n : Nat} {ip : Addr} {x : View}

def RxPrefixCopy (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (ip : Addr) : Prop :=
    ∃ cost, (cost = 195 ∨ cost = 208) ∧
      Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (Prefix w e sig)) cost (j+1) (traceWith e sig b (j+1))
      (fun l c => CopyGuard.Active (traceWith e sig b) 0 l ∧
        Frame RunService.CounterBytes (traceWith e sig b (j+1)).cpu.external c.cpu.external ∧
        Span e sig (Prefix w e sig) (j+1) (traceWith e sig b (j+1)) l c ∧
        ∃ k a, AtDispatchEntry w e sig b j 0 ip k a ∧ k+195 ≤ l ∧
        SlotModel.Selected w e 0 c ∧ Kept a c ∧ DataKept a c ∧
        ∃ z, (∃ y, Fresh 0 (view a) y ∧
          SysTransition.Handler y (regRax (traceWith e sig b j).cpu).toNat 0x200cae z ∧
          z.regs[7] = 0x20d210 ∧ z.regs[6] = regRdi (traceWith e sig b j).cpu ∧
          z.regs[2] = regRsi (traceWith e sig b j).cpu) ∧ Matches z (view c))

theorem rxDispatchFrom (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (network : RxPrefixCopy w e sig b j ip) :
    RxDispatchCopy w e sig b j ip := by
  have hb := ent.here.boot
  obtain ⟨dev,reg⟩ := ent.src.user.system.device.transition hb ent.tr ent.src.registered
  obtain ⟨cost,len,first⟩ := network
  have sent := ent.current.1.plan hb rfl call.covered dev reg first
    (fun _ step => (Prefix.passive (b := b) hb.1 step.1).1)
  refine ⟨cost,len,(sent.map (Q := CopyGuard.WithBoundary e sig b (RxDispatchTick w e sig b))
    fun _ _ _ _ _ s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩).weaken ?_⟩
  rintro i a ⟨⟨act,frame,path,k,c,atD,lo,sel,kp,dk,x,⟨y,fresh,hd,proc,dest,size⟩,mt⟩,
    actual,cov,safe,held⟩
  have origin := atD.origin
  have perm : Permitted 0 y :=
    (permitted_iff origin.roles origin.entered origin.runnable origin.current
      (origin.guards.trans fresh.guards)).mpr svc
  have eq : (regRax (traceWith e sig b j).cpu).toNat = 35 := by rw [nr]; rfl
  rw [eq] at hd
  have state := dev.guardedInterval hb call.covered safe reg
  refine ⟨act,actual,cov,?_,path,state.finish frame,state.registration,held,sel,
    rxPrefixDma ent call path,k,c,y,x,atD,lo,kp,dk,fresh,hd,perm,mt,proc,dest,size⟩
  subst a
  have req := call.start.request svc
  rw [eq] at req
  exact Prefix.requestSpan hb.1 call.covered req path

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem rxLiveFrom
    (entry : ∀ {w e sig b j n ip}, IssuedCall w e sig b j 0 n ip →
      Transport.service KernelLinkMap.pinned (traceWith e sig b) j →
      regRax (traceWith e sig b j).cpu = 35 → RxPrefixCopy w e sig b j ip) :
    CopyGuard.MatchedRow (fun r _ s k => r = 35 ∧ Transport.service KernelLinkMap.pinned s k)
      AnswerStop := by
  intro w e sig b j i n ip ent call accepts queue
  obtain ⟨num,svc⟩ := accepts
  have nr : regRax (traceWith e sig b j).cpu = 35 := BitVec.eq_of_toNat_eq (by simpa using num)
  obtain rfl := serviceSlot ent.src svc
  have res : RxResident e sig b j (traceWith e sig b j) := by
    intro up
    obtain ⟨_,h,_,managed⟩ := queue.1 up
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  have dispatch := rxDispatchFrom ent.backedVisit.forgetBacking call svc nr (entry call svc nr)
  obtain ⟨cost,pos,path⟩ := rxAnswerPlanGuardCopy ent.backedVisit.forgetBacking call svc nr dispatch
    (rxCallCutOfEntry ent call res)
  refine ⟨cost,pos,(path.history.map (Q := CopyGuard.MatchedTick VisitInvariant w e sig b)
    fun _ _ _ _ _ s => ⟨NetRun.DenialVisit.MatchedTick.receive s.1,s.2⟩).weaken ?_⟩
  rintro l y ⟨span,_,out,stop⟩
  have rest := span.map (Q := RxRestTick w e sig b j) fun _ _ _ _ _ s => RxMatchedTick.rest s.1
  exact ⟨stop,out.transfer,out.parkRest ent rest stop,out.issuing ent queue.1,
    out.adminLive ent queue.1 queue.2⟩

end Kernel.Proofs.Direct.CopyGuard
