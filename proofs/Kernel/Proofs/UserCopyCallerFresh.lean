import Kernel.Proofs.UserCopyCallerVector
import Kernel.Proofs.UserCopyCallerBody
import Kernel.Proofs.UserCopyFreshEntry
import Kernel.Proofs.VisitReadFreshLocal
import Kernel.Proofs.VisitWriteFreshLocalBody
import Kernel.Proofs.VisitVectorReadLocalBody
import Kernel.Proofs.VisitVectorWriteLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall readTrapPlanXKS slotStores_dma slotStores_nic)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem readRepliedLocalChecked (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 0) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  obtain ⟨c0,front⟩ := CopyGuard.entryPlan entry call (cost := 183) (by rw [nr]; decide)
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun l c => Replied w e sig b j i ip l c ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
      rintro l h ⟨whole,_,active,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
      have span := whole.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ t => t.1
      have cut := entry.cut span
      have hd0 : SlotModel.SysTransition.Handler y 0 0x200cae x := by
        rw [nr] at hd
        exact hd
      obtain ⟨ready,seg,callR,stk,res,fs,arg,code,_⟩ :=
        readEntry call entry.src pre ent hist rd kc fresh hd0 mt
      obtain ⟨nb,_,path⟩ := CopyGuard.readTrapPlanXKS (C := i ≠ 0) (sig := sig) (j := l)
        call.env ready seg id callR stk res fs arg (by decide) code
      have raw := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.bodyPlan
        (test := CopyGuard.Caller.handler i) entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd0 mt path
        slotStores_dma (slotStores_nic entry.here.boot.1)
      have phys := CopyGuard.onTrace (P := PhysicalTick VisitInvariant w e sig b)
        raw cut.actual cut.covered active (fun t => t.priv)
      refine ⟨nb,phys.weaken ?_⟩
      rintro t c ⟨body,secure,mx,post,cs⟩
      refine ⟨readFinish entry.src call pre ent hist rd kc kp dk fresh hd0 mt body secure mx post cs,
        (VisitWrite.dispatchFilter ent fresh hd0 mt).trans ?_⟩
      refine (RunGuardCold.Fresh.freshFrame post).mono ?_
      intro q hq
      refine ⟨ReapTables.filterInput hq,fresh_untouched (.inr (.inl ?_))⟩
      unfold Window at hq
      omega)
  exact ⟨c0+183+m,by omega,plan.history.weaken fun out => out.2⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem repliedLocalChecked (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 1) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost (j+1)
      (traceWith e sig b (j+1)) (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  have hw : valid w := entry.here.boot.1
  obtain ⟨c0,plan1⟩ := CopyGuard.entryPlan entry call (cost := 183) (by rw [nr]; decide)
  obtain ⟨m,plan⟩ := Cost.bindVariable plan1.history
    (S := fun l c => Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
    rintro l h ⟨whole,_,active,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have span := whole.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ t => t.1
    have cut := entry.cut span
    have hd1 : SysTransition.Handler y 1 0x200cae x := by
      rw [nr] at hd
      exact hd
    obtain ⟨ready,seg,wsrc,code⟩ := writeEntry call entry.src pre ent hist rd kc fresh hd1 mt
    obtain ⟨nb,_,path⟩ := CopyGuard.writeTrapPlanSK (C := i ≠ 0) (sig := sig) (k := l)
      call.env hw id wsrc ready seg code
    have raw := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.bodyPlan
      (test := CopyGuard.Caller.handler i) entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd1 mt path
      (fun _ _ hp => SysTransition.PoolLog.not_dma hp)
      (fun _ _ hp => SysTransition.PoolLog.not_nic hw hp)
    have body := CopyGuard.onTrace (P := PhysicalTick VisitInvariant w e sig b)
      raw cut.actual cut.covered active (fun t => t.priv)
    refine ⟨nb,body.weaken ?_⟩
    rintro l2 c ⟨ticks,secure,mx,res2,kc2⟩
    refine ⟨finishOf entry.src call pre ent hist rd kc kp dk fresh hd1 mt ticks secure mx
      res2 (fun _ out => writeDone rfl wsrc out) kc2,?_⟩
    apply (dispatchFilter ent fresh hd1 mt).trans
    apply (SysTransition.writeFilterFrame wsrc res2).mono
    intro q hq
    unfold Window at hq
    exact ⟨hq.1,by omega⟩)
  refine ⟨c0+183+m,by omega,plan.history.weaken ?_⟩
  rintro l c ⟨_,lo,r⟩
  exact ⟨lo,r⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}

theorem readvRepliedLocalChecked (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 2) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b)
      cost (j+1) (traceWith e sig b (j+1))
      (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  obtain ⟨c0,front⟩ := CopyGuard.entryPlan entry call (cost := 183) (by rw [nr]; decide)
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun l c => Replied w e sig b j i ip l c ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
      rintro l h ⟨whole,_,active,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
      have span := whole.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ t => t.1
      have cut := entry.cut span
      have hd2 : SlotModel.SysTransition.Handler y 2 0x200cae x := by
        rw [nr] at hd
        exact hd
      obtain ⟨ready,seg,caller,env,fs,pool,_,code⟩ :=
        readvFreshEntry call entry.src pre ent hist rd kc fresh hd2 mt
      obtain ⟨nb,_,path⟩ :=
        Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.SlotModel.VectorIO.readvTrapPlanS0 (C := i ≠ 0) (sig := sig)
        (j := l) call.env caller env id ready seg fs pool code
      have raw := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.bodyPlan0
        (test := CopyGuard.Caller.handler i) entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd2 mt
        path SlotModel.SysTransition.slotStores_dma
        (SlotModel.SysTransition.slotStores_nic entry.here.boot.1)
      have actual := CopyGuard.onTrace (P := PhysicalTick VisitInvariant w e sig b)
        raw cut.actual cut.covered active (fun t => t.priv)
      refine ⟨nb,actual.weaken ?_⟩
      rintro l2 c ⟨body,secure,mx,res,kc2⟩
      have filter := (VisitWrite.dispatchFilter ent fresh hd2 mt).trans
        ((SlotModel.VectorIO.readvKeptFrame res).mono filterUntouched)
      exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd2 mt
        (readvEndAt kc body secure mx res kc2),filter⟩)
  refine ⟨c0+183+m,by omega,plan.history.weaken ?_⟩
  rintro _ _ ⟨_,lo,rp⟩
  exact ⟨lo,rp⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorVisit

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem writevRepliedLocalChecked {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr}
    (entry : PhysicalEntry VisitInvariant w e sig b j i)
    (call : SysTransition.IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 3) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b)
      cost (j+1) (traceWith e sig b (j+1))
      (fun l c => j+1+cost ≤ l ∧ Replied w e sig b j i ip l c ∧
        Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) := by
  obtain ⟨c0,front⟩ := CopyGuard.entryPlan entry call (cost := 183) (by rw [nr]; decide)
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun t c => Replied w e sig b j i ip t c ∧
      Frame (Window 0x62a9c0 22) (traceWith e sig b j).cpu.external c.cpu.external) (by
    rintro l h ⟨whole,_,active,req,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have span := whole.map (Q := PhysicalTick VisitInvariant w e sig b) fun _ _ _ _ _ t => t.1
    have cut := entry.cut span
    have hd3 : SysTransition.Handler y 3 0x200cae x := by rw [nr] at hd; exact hd
    have dispatch := VisitWrite.dispatchFilter ent fresh hd3 mt
    obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
      writevFreshEntry call entry.src pre ent hist rd kc fresh hd3 mt
    obtain ⟨nb,_,body⟩ :=
      Kernel.Proofs.CopyTrack.Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit.writevBodyFilter (sig := sig) (j := l)
      call.env caller env ready seg fs io code
    have raw := Kernel.Proofs.CopyPlan.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitRead.bodyPlan0
      (test := CopyGuard.Caller.handler i) entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd3 mt
      body (fun _ _ hp => SysTransition.PoolLog.not_dma hp)
      (fun _ _ hp => SysTransition.PoolLog.not_nic entry.here.boot.1 hp)
    have physical := CopyGuard.onTrace (P := PhysicalTick VisitInvariant w e sig b)
      raw cut.actual cut.covered active (fun t => t.priv)
    refine ⟨nb,physical.weaken ?_⟩
    rintro t c ⟨steps,secure,mx,out,kernel,filter⟩
    exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd3 mt
      (writevEndAt kc steps secure mx out kernel),dispatch.trans filter⟩)
  refine ⟨c0+183+m,by omega,plan.history.weaken ?_⟩
  exact fun post => ⟨post.2.1,post.2.2⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VectorWriteVisit
