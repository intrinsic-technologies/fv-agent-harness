import Kernel.Proofs.SysTransitionCheckedRefusal
import Kernel.Proofs.HighCopyQuietTick
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.FlowCertAssemblyResourceVisit
import Kernel.Proofs.AssemblySliceRefusedCase
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

theorem QuietTick.pid {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {x y : PlatformState} {o : StepObs}
    (s : SlotModel.SysTransition.PidStep w e sig k x y o) (b : PlatformState) :
    QuietTick w e sig b k x y o :=
  ⟨⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩,s.beforeStore,(RunService.QuietCpu.dispatch s.dispatch).empty⟩

end Kernel.Proofs.Direct.Assembly.Slice

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

theorem quietAnswer {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n m : Nat} {i : Fin 16} {ip r : Addr}
    (h : IssuedCall w e sig b j i n ip) (hb : Booted pin w e b)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (ans : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      Resume.PlanCost e sig (Step w e sig) m k a (Scheduled w e sig b j i ip k a m r)) :
    ∃ cost, (cost = m ∨ cost = m+13) ∧
      Resume.PlanCost e sig (Assembly.Slice.QuietTick w e sig b) cost (j+1)
        (traceWith e sig b (j+1))
        (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
          j+1+cost ≤ l ∧ Queued w e (traceWith e sig b) j i r d ∧
          UserRun.Conditions w sig l d ∧ Assembly.Commons w e sig b l d ∧
          RunService.Registration e sig b l d ∧ Assembly.Slice.PeerState i d) := by
  obtain ⟨c,sz,entry⟩ := h.entryControl
  have plan : Resume.PlanCost e sig (PidStep w e sig) (c+m) (j+1) (traceWith e sig b (j+1))
      (fun l d => Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) l d ∧
        j+1+(c+m) ≤ l ∧ ∃ k a, Scheduled w e sig b j i ip k a m r l d) := by
    apply ((entry.map (Q := PidStep w e sig) fun _ _ _ _ _ s => .inl s).history).bind
    rintro k a ⟨path,lo,ent⟩
    apply ((ans ent).map (Q := PidStep w e sig) fun _ _ _ _ _ s => .inr s).history.weaken
    rintro l d ⟨tail,hi,out⟩
    exact ⟨path.trans tail,by omega,k,a,out⟩
  refine ⟨c+m,by omega,
    (plan.map fun _ _ _ _ _ hit => Assembly.Slice.QuietTick.pid hit b).weaken ?_⟩
  rintro l d ⟨path,lo,k,a,out⟩
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    Kernel.Proofs.Direct.SlotModel.ProcessRun.exec_interval h hb src.user chk src.registered path
  exact ⟨path,lo,out.queued,out.conditions,
    ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters h),
      ProcessDescriptors.Fixed.pidRegistry h path src.user.system.fixed⟩,
    svc.registration,queuedPeer src.peers out.queued⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

open Assembly (Here)
open Assembly.Slice (Costed QuietTick LaterUser UserResources Refused)
open SlotModel.SysTransition (IssuedCall)
open BootPair (VisitAt)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i : Fin 16} {ip : Addr} {poll : Resume.Post}

theorem refusedQuiet
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (log : UserRun.UserEdge w e sig b i j (traceWith e sig b j)
      (traceWith e sig b (j+1)) (obsWith e sig b j))
    (call : IssuedCall w e sig b j i n ip)
    (h : Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j) :
    ∃ r cost, 0 < cost ∧
      Resume.PlanCost e sig (QuietTick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (AnswerPost w e sig b j i r cost) := by
  have chk := (log.user src.user.cpu.ready.slot.user.cpl).1
  rcases h with nr | ⟨raw, other⟩
  · obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.quietAnswer call p.boot src chk
      fun ent => SlotModel.SysTransition.History.unknownLogged ent call.env nr
    exact ⟨_,cost,by omega,plan⟩
  · have raw' := Kernel.Proofs.Direct.SlotModel.SysTransition.ServiceNumber.of_toNat raw
    obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.quietAnswer call p.boot src chk
      fun ent => SlotModel.SysTransition.History.rawDeniedLogged ent call.env other raw'
    exact ⟨_,cost,by omega,plan⟩

theorem refusedReady {r : Addr} {cost k : Nat} {x : PlatformState}
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip) (positive : 0 < cost)
    (post : AnswerPost w e sig b j i r cost k x) :
    AnswerReady w e sig b (UserResources w) i r k x := by
  obtain ⟨path,_,q,_⟩ := id post
  have res : UserResources w x := src.resources.queued p.boot call path q
  exact AnswerPick.ready ⟨p,src,post⟩ positive res

end Kernel.Proofs.Direct.RunGuardCold
