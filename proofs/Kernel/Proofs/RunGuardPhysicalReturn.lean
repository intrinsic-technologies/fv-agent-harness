import Kernel.Proofs.AssemblyTracePlan
import Kernel.Proofs.ScheduleRunVisitRecord
import Kernel.Proofs.SysTransitionReturnGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.ReturnLog
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel (KernelInterruption)
open SlotModel.SysTransition (ReturnChecked)
open Schedule (Logged)
open Schedule.UserReturn (IretCheck)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a c : PlatformState} {o : StepObs} {pc f : Addr} {i : Fin 16} {P : Check} {R : Resume.Post}

def Position (e : PlatformEnv) (sig : SignalSchedule) (pc : Addr) : Resume.Post :=
  fun k a => a.cpu.CPL = 0 →
    a.cpu.RIP = pc ∨ (a.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc ∧
      a.cpu.Event_Blocked.NMI_BLOCKED = true ∧
      ∀ {d r}, Edge e sig k a d r → d.cpu.RIP = pc)

theorem Position.interrupt (cur : Position e sig pc k a)
    (distinct : pc ≠ KernelLinkMap.pinned.nmiIretqPc)
    (step : KernelInterruption w e sig k a c o) : Position e sig pc (k+1) c := by
  have src := cur step.priv.1
  intro _
  cases step with
  | enter p =>
    rcases src with loc | ⟨_,blocked,_⟩
    · refine .inr ⟨p.trip.delivery.rip,p.trip.block.2,?_⟩
      intro d r edge
      have same := (PlatformStepResult.next.inj (edge.symm.trans p.trip.leave)).1
      rw [same]
      exact p.trip.restore.resumes.2.1.trans loc
    · have bad := p.trip.block.1.symm.trans blocked
      contradiction
  | leave p =>
    rcases src with loc | ⟨_,_,back⟩
    · exact (distinct (loc.symm.trans p.trip.delivery.rip)).elim
    · exact .inl (back p.trip.leave)

structure Final (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (pc : Addr)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  site : a.cpu.RIP = pc ∨ a.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc
  rx : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  stable : Frame (Resume.StableByte w) a.cpu.external c.cpu.external
  stores : KernelInterruption w e sig k a c o ∨
    (storesAt e (raiseSignal (sig k) a) = [] ∧ c.cpu.CPL = 3)

def Tagged (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (pc : Addr)
    (P : Check) : Check := fun k a c o => P k a c o ∧ Final w e sig pc k a c o

theorem tag (plan : Resume.PlanCost e sig P n k a R) (atPC : a.cpu.RIP = pc)
    (distinct : pc ≠ KernelLinkMap.pinned.nmiIretqPc) (rx : pc ≠ FsRun.lm.rxCopyEntryPc)
    (step : ∀ {t x y r}, P t x y r →
      KernelInterruption w e sig t x y r ∨
        (x.cpu.CPL = 0 ∧ storesAt e (raiseSignal (sig t) x) = [] ∧ y.cpu.CPL = 3 ∧
          Frame (Resume.StableByte w) x.cpu.external y.cpu.external)) :
    Resume.PlanCost e sig (Tagged w e sig pc P) n k a R := by
  have init : Position e sig pc k a := fun _ => .inl atPC
  refine (plan.mapState (Q := Tagged w e sig pc P) init ?_).weaken fun h => h.1
  intro t x y r _ s cur
  have loc (priv : x.cpu.CPL = 0) :
      (x.cpu.RIP = pc ∨ x.cpu.RIP = KernelLinkMap.pinned.nmiIretqPc) ∧
        x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
    rcases cur priv with here | ⟨mid,_⟩
    · exact ⟨.inl here,fun hit => rx (here.symm.trans hit)⟩
    · exact ⟨.inr mid,by rw [mid]; decide⟩
  rcases step s with irq | ⟨priv,empty,user,fr⟩
  · exact ⟨⟨s,(loc irq.priv.1).1,(loc irq.priv.1).2,irq.stable,.inl irq⟩,
      cur.interrupt distinct irq⟩
  exact ⟨⟨s,(loc priv).1,(loc priv).2,fr,.inr ⟨empty,user⟩⟩,
    fun zero => by rw [user] at zero; contradiction⟩

theorem sysret (plan : Resume.PlanCost e sig
    (Registry.PC.protect (ReturnChecked w e sig i f)) 1 k a R)
    (pc : a.cpu.RIP = 0x207159) :
    Resume.PlanCost e sig (Tagged w e sig 0x207159
      (Registry.PC.protect (ReturnChecked w e sig i f))) 1 k a R := by
  refine tag plan pc (by decide) (by decide) ?_
  intro t x y r s
  have step := s.1.1
  have fr := step.stable
  cases step with
  | pause p => exact .inl p
  | sysret h q => exact .inr ⟨h.core.priv,q.bus.stores,q.slot.user.cpl,fr⟩

theorem iret (plan : Resume.PlanCost e sig (Logged e sig (IretCheck w e sig)) 1 k a R)
    (pc : a.cpu.RIP = 0x2071c6) :
    Resume.PlanCost e sig (Tagged w e sig 0x2071c6
      (Logged e sig (IretCheck w e sig))) 1 k a R := by
  refine tag plan pc (by decide) (by decide) ?_
  intro t x y r s
  rcases s.1.1 with p | ⟨ctrl,_,user,_⟩
  · exact .inl p
  exact .inr ⟨ctrl.ready.core.priv,ctrl.stores,user,ctrl.frame.mono fun _ hp => hp.2⟩

end Kernel.Proofs.Direct.RunGuardCold.ReturnLog
