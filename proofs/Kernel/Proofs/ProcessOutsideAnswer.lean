import Kernel.Proofs.ProcessOutsidePeers
import Kernel.Proofs.ProcessOutsideFollow
import Kernel.Proofs.ProcessOutsideFileTick
import Kernel.Proofs.SlotAnswerFramed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

namespace Save.Safe

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

omit [Kernel.Proofs.NetworkConfig] in
theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Direct.LoaderBoundary.Avoids Save.Protected (Write.store (x.regs[4]-8) v).journal :=
  (CopyGuard.Dispatch.pushLog h v).mono Save.inside

end Save.Safe

outside_driver Safe.Cert.bind
outside_driver Safe.Cert.weaken
outside_driver Safe.Cert.atPc
outside_driver Safe.Cert.jcc
outside_driver Safe.Cert.jcc32
outside_driver Safe.Cert.jump
outside_driver Safe.Route.trans
outside_driver Safe.compare_short
outside_driver Safe.compare_near
outside_driver Safe.number_check
outside_driver Safe.prologue
outside_driver Safe.load_arguments
outside_driver Safe.Selected.travel
outside_driver Safe.select

copy_replay Kernel.Proofs.OutsideFollow [
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Words =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Words,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Words.input =>
    Kernel.Proofs.Direct.ProcessOutside.Save.Words.input
] in Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedAnswerPlan
     Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedPidAnswer

theorem answerWithPeers {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n cost : Nat} {i : Fin 16} {ip r : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pos : 0 < cost)
    (cert : ∀ {x}, Origin (traceWith e sig b) j i ip x → Save.Safe.Proof cost x (Answer i x r)) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Stopped w e sig b j i) := by
  obtain ⟨m,sz,plan⟩ :=
    Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedPidAnswer
      call fun src =>
        Kernel.Proofs.OutsideFollow.Kernel.Proofs.Direct.SlotModel.SysTransition.History.framedAnswerPlan
          src call.env ((cert src.origin).mono Save.sub)
  refine (plan.toPrefix.map (Q := FileTick) ?_).weaken ?_
  · rintro k a c o _ (early|later)
    · exact fileTickOfPid ent.here.boot.1 (.inl early.1.1)
        ((Driver.Framed.entryFrame early).mono fun _ hp => Save.Words.input _ (.inr hp))
    exact fileTickOfPid ent.here.boot.1 (.inr later.1.1.1) (later.2.1.mono fun _ hp => .inr hp)
  rintro l d ⟨path,lo,_,_,out⟩
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call ent.here.boot ent.src.user chk ent.src.registered path
  have post : RunGuardCold.AnswerPost w e sig b j i r m l d :=
    ⟨path,lo,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call path ent.src.user.system.fixed⟩,
      svc.registration,History.queuedPeer ent.src.peers out.queued⟩
  exact ⟨⟨r,RunGuardCold.refusedReady ent.here ent.src call (by omega) post⟩,
    fun _ ne => (History.queuedHeld out.queued ne).mono fun _ hp => hp.held⟩

theorem answerPlan {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n cost : Nat} {i : Fin 16} {ip r : Addr}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pos : 0 < cost)
    (cert : ∀ {x}, Origin (traceWith e sig b) j i ip x → Save.Safe.Proof cost x (Answer i x r)) :
    Resume.PrefixPlan e sig FileTick (j+1) (traceWith e sig b (j+1))
      (Assembly.Slice.AnswerStop w e sig b j i) := by
  exact (answerWithPeers ent call pos cert).weaken fun stop => stop.1

end Kernel.Proofs.Direct.ProcessOutside
