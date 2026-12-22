import Kernel.Proofs.AssemblyStrongTick
import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.AssemblySliceRefusedTyped
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall PidStep)
open SlotModel.SysTransition.History (Scheduled pidAnswer queuedPeer getpidPlan)
open RunGuardCold (refusedTyped refusedReady ExecPick)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem StrongTick.pid {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {x y : PlatformState} {o : StepObs}
    (s : PidStep w e sig k x y o) (b : PlatformState) :
    StrongTick w e sig b k x y o :=
  ⟨CheckedRest.ofQuiet (QuietTick.pid s b),RunIngress.PairedAll.any (RunIngress.PairedAny.pid s)⟩

theorem StrongCosted.scheduled {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n m cost : Nat} {i : Fin 16} {ip r : Addr}
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j)
      (traceWith e sig b (j+1)) (obsWith e sig b j))
    (call : IssuedCall w e sig b j i n ip) (pos : 0 < cost)
    (plan : Resume.PlanCost e sig (PidStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ ∃ k a, Scheduled w e sig b j i ip k a m r l d)) :
    StrongCosted w e sig b (AnswerStop w e sig b j i) (j+1) (traceWith e sig b (j+1)) := by
  refine ⟨cost,pos,(plan.map (Q := StrongTick w e sig b)
    (fun _ _ _ _ _ hit => StrongTick.pid hit b)).weaken ?_⟩
  rintro l d ⟨path,lo,k,a,out⟩
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call p.boot src.user chk src.registered path
  exact ⟨r,refusedReady p src call pos ⟨path,lo,out.queued,out.conditions,
    ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
      ProcessDescriptors.Fixed.pidRegistry call path src.user.system.fixed⟩,
    svc.registration,queuedPeer src.peers out.queued⟩⟩

theorem refusedRowStrong :
    RowWith StrongCosted (fun r _ s k => Refused r s k) AnswerStop := by
  intro w e sig b k i n ip p src log call _ h
  obtain ⟨r,m,cost,pos,plan⟩ := refusedTyped call h
  exact StrongCosted.scheduled p src log call pos plan

theorem getpidRowStrong : RowWith StrongCosted (fun r _ _ _ => r = 31) AnswerStop := by
  intro w e sig b k i n ip p src log call _ nr
  have rax : regRax (traceWith e sig b k).cpu = 31 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  obtain ⟨cost,sz,plan⟩ := pidAnswer call (fun ent => getpidPlan ent call.env rax)
  exact StrongCosted.scheduled p src log call (by omega : 0 < cost) plan

theorem exitRowStrong : RowWith StrongCosted (fun r _ _ _ => r = 25) ExitStop := by
  intro w e sig b k i n ip p src log call _ nr
  have rax : regRax (traceWith e sig b k).cpu = 25 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  obtain ⟨cost,sz,plan⟩ := SlotModel.ProcessExit.exit_history_full call rax
  have strong := plan.map (Q := StrongTick w e sig b) fun _ _ _ _ _ hit => StrongTick.pid hit b
  exact ⟨cost,by omega,strong.weaken fun out => ⟨⟨p,src,log,n,ip,out.1⟩,out.2⟩⟩

theorem execDeniedRowStrong :
    RowWith StrongCosted (fun r i s k => r = 23 ∧ ExecClosed i s k) AnswerStop := by
  intro w e sig b k i n ip p src log call _ ok
  obtain ⟨nr,closed⟩ := ok
  have rax : regRax (traceWith e sig b k).cpu = 23 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  obtain ⟨cost,sz,plan⟩ := SlotModel.ProcessRun.exec_history_closed call rax closed
  have pos : 0 < cost := by omega
  refine StrongCosted.ofPlan plan pos (fun _ _ _ _ _ hit => StrongTick.pid hit b) ?_
  intro l d path lo v
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨sys,registered,_⟩ := v.commons p.boot src.user chk src.registered
  have pick : ExecPick w e sig b k n i ip cost l d :=
    ⟨p,src,path,lo,v,v.conditions,sys,registered,v.peers src.peers⟩
  exact ⟨_,pick.answer pos⟩

end Kernel.Proofs.Direct.Assembly.Slice
