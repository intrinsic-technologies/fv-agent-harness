import Kernel.Proofs.ProcessForkReply
import Kernel.Proofs.FamilyForkExhaustedPost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (role_eq)
open SlotModel.SysTransition (PidStep OutsideFork ForkNM Reply)
open SlotModel.ProcessRun (ForkEntry ForkReturn ForkError forkStack fork_stack_frame source_roles source_stack)
open SlotModel.ProcessRun.Family (Exhausted FStep)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y : PlatformState} {p : Fin 16} {j k t : Nat} {ip : Addr} {z : View}

theorem preparedPeers (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (body : Span e sig (Schedule.SaveCheck w e sig p) k a t x)
    (fr : Frame (ForkNM p) (traceWith e sig b j).cpu.external x.cpu.external) :
    ForkPeers p (traceWith e sig b j) x := by
  intro i ne _
  have hw := ent.here.boot.1
  have he := ent.here.boot.2.1
  have first := (ent.log.peerReads ne).trans (pidReads he hw pre i)
  have hi := body.fold (fun _ u => Frame (c6iMetalLayout.slotRange i).contains
    a.cpu.external u.cpu.external) (Frame.refl _) fun _ _ _ _ old _ hit =>
      old.trans (SlotModel.ProcessRun.save_slot he hw hit i)
  have desc := body.fold (fun _ u => UserRun.TableFrame a u) (Frame.refl _)
    fun _ _ _ _ old _ hit => old.trans hit.descriptors
  refine ⟨peerSurvivor fr ne,?_,role_eq ((ForkNM.guards fr).mono fun _ h => .inr h)
    i (by decide) (by decide)⟩
  rintro q (slot | page | tab)
  · exact (hi q slot).trans (first q (.inl slot))
  · exact ForkNM.held fr ne q (.inl page.1)
  · exact (desc.fields q tab).trans (first q (.inr (.inr tab)))

theorem exhaustedReply (handler : ForkEntry p (view x))
    (ret : ForkReturn (view x).regs (forkStack (view x).regs x.cpu.external)
      0xfffffffffffffff5 z)
    (sel : SlotModel.Selected w e p a) (mt : Matches z (view a))
    (keep : SlotModel.Kept x a) (data : SlotModel.DataKept x a)
    (mx : a.cpu.MXCSR = x.cpu.MXCSR) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (SlotModel.SysTransition.Driver.Framed.Step w e sig) 14 t a
      (fun l d => t+14 ≤ l ∧ Exhausted w e p x d) := by
  have reply : Reply p z := ⟨ret.pc,ret.sp,ret.bx.trans handler.bx,ret.r15.trans handler.r15⟩
  have st : memLoad z.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ret.ram]
    refine ((fork_stack_frame (view x).regs x.cpu.external).load ?_).trans handler.outer
    exact ⟨by decide,by decide,fun _ lo _ => by change 0x123ff48 ≤ _ at lo; unfold Window; omega⟩
  have run : memLoad z.ram (SlotModel.SysTransition.stateCell p) 32 = 1 := by
    rw [ret.ram,SlotModel.SysTransition.state_field]
    exact ((source_roles (source_stack p (view x).regs x.cpu.external)).load
      (Kernel.Proofs.Direct.ProcessRun.role_inside p (by decide) (by decide))).trans handler.run
  have cert := SlotModel.ProcessRun.ForkFramed.Safe.Reply.nonblocking reply st run
    (by rw [ret.ax]; decide)
  apply (SlotModel.SysTransition.Driver.Framed.follow (sig := sig) (k := t) he sel cert mt).history.weaken
  rintro l d ⟨path,len,sd,kd,dd,v,⟨schedule,mem⟩,md⟩
  have out : ForkError p (forkStack (view x).regs x.cpu.external) 0xfffffffffffffff5 v :=
    ⟨schedule,by rw [mem,ret.ram,ret.ax]⟩
  have frames := md.mem
  rw [out.mem] at frames
  exact ⟨len,sd,keep.trans kd,data.trans dd,
    (SlotModel.SysTransition.History.Step.mxcsrEq (SlotModel.SysTransition.Driver.Framed.Step.path path)).trans mx,
    (out.actual md).1,frames⟩

end Kernel.Proofs.Direct.ProcessFiles
