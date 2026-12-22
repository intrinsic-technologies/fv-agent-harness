import Kernel.Proofs.RegistryActive
import Kernel.Proofs.RegistryPCKernel
import Kernel.Proofs.RegistryPCReturn
import Kernel.Proofs.ScheduleRunIretLive
import Kernel.Proofs.UserRunTables
import Kernel.Proofs.PrepTablesUserInstrGdt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution Kernel.Spec.PageTable Direct Direct.Schedule.UserReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a c d : PlatformState} {k i j : Nat} {o r : StepObs} {ip sp fl : Addr}

def LaunchStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => SlotModel.KernelChecked w e sig k a c o ∨ Schedule.Control w e sig k a c o

theorem LaunchStep.live (h : LaunchStep w e sig k a c o) : Live.Tracked w e sig k a c o :=
  h.elim SlotModel.KernelChecked.live Schedule.Control.live

theorem LaunchStep.modelReplay (h : LaunchStep w e sig k a c o) : BootPair.ModelReplay w e sig k a :=
  by
    rcases h with slot | ctrl
    · exact slot.modelReplay
    · exact ctrl.replay

theorem LaunchStep.tables (h : LaunchStep w e sig k a c o) : UserRun.TableFrame a c := by
  rcases h with ret | ctrl
  · exact UserRun.TableFrame.kernel ret
  obtain ⟨t,svc,mem⟩ := ctrl.service
  have keep := svc.frame
  rw [mem] at keep
  exact (UserRun.TableFrame.raise a (sig k)).trans
    (keep.mono fun _ hp => (Gdt.fixed ctrl.ready.world hp).1.2)

theorem launch_tables (path : Span e sig (PC.protect (LaunchStep w e sig)) i a j c) :
    UserRun.TableFrame a c :=
  path.fold (fun _ u => UserRun.TableFrame a u) (Frame.refl _)
    fun _ _ _ _ prev _ step => prev.trans step.1.tables

structure Waiting (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (online : Bool) (ip sp fl : Addr) (k : Nat) (a : PlatformState) : Prop where
  inputState : Scheduled w e sig b online k a
  pc : a.cpu.RIP = 0x2071c6
  ax : a.cpu.GPR[0] = 0
  root : a.cpu.CR3 = c6iMetalLayout.slotPml4 0
  current : memLoad a.cpu.external 0x20d1f0 32 = 0
  stack : AtReturn (input e a) ip sp fl

structure Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (online : Bool) (ip sp fl : Addr) (j : Nat) (c : PlatformState) : Prop where
  state : traceWith e sig b j = c
  covered : CoveredPrefix e sig b j
  launch : Launch (traceWith e sig b) j
  status : PublishedStatus (traceWith e sig b) (obsWith e sig b) j online
  pages : KeyPages w online c.cpu.external
  history : PC.Before (traceWith e sig b) j → FirstState (traceWith e sig b) j
  issue : ∃ k a, j = k+1 ∧ Waiting w e sig b online ip sp fl k a ∧
    AtIret w e (raiseSignal (sig k) a) ip sp fl ∧ c = resumed e (raiseSignal (sig k) a) ip sp fl

theorem Waiting.skip (h : Waiting w e sig b online ip sp fl k a) : PC.skip a := by
  unfold PC.skip
  rw [h.pc]
  decide

theorem Waiting.pause (h : Waiting w e sig b online ip sp fl k a)
    (p : SlotModel.KernelPause w e sig k a d c o r) :
    Waiting w e sig b online ip sp fl (k+2) c := by
  have ready := h.inputState.ready
  have post := p.kernel h.inputState.kernel
  obtain ⟨kept,mt⟩ := SlotModel.Kept.resume ready p.ready p.trip p.mx
  have path := p.kernelDetour.span.map (Q := SlotModel.KernelChecked w e sig)
    fun _ _ _ _ _ check => .inl check
  have hf : Frame Inputs a.cpu.external c.cpu.external := mt.mem
  have sp' : c.cpu.GPR[4] = 0x123ffd8 := (congrArg (·[4]) mt.regs).trans h.stack.sp
  exact ⟨h.inputState.block path p.ready post (hf.mono fun _ => scheduler_inputs),
    mt.pc.trans h.pc,(congrArg (·[0]) mt.regs).trans h.ax,kept.root.trans h.root,
    (hf.load (n := 32) (a := 0x20d1f0) (by direct_bounds)).trans h.current,
    AtReturn.of_slot p.ready post.segments post.data (h.stack.stack.frame hf) sp' h.stack.low⟩

theorem Waiting.issue (h : Waiting w e sig b online ip sp fl k a)
    (he : EnvValid c6iMetalLayout e) (clear : ¬ Resume.Pending (raiseSignal (sig k) a)) :
    let u := raiseSignal (sig k) a
    let z := resumed e u ip sp fl
    let ev := observed e u ip sp fl
    Edge e sig k a z ev ∧ PC.protect (LaunchStep w e sig) k a z ev ∧
    Returned w e sig b online ip sp fl (k+1) z ∧ Resume.Carries sig k a z := by
  have cur := h.inputState
  have step : AtIret w e (raiseSignal (sig k) a) ip sp fl :=
    ⟨cur.ready.raise _,clear,(raised_fields (sig k) a).2.2.2.2.2.1.trans h.pc,
      raised_return cur.ready h.stack _,InterruptBuffer.ordered he _⟩
  have edge : Edge e sig k a (resumed e (raiseSignal (sig k) a) ip sp fl)
      (observed e (raiseSignal (sig k) a) ip sp fl) := step.bus.retire
  obtain ⟨cov,next,_⟩ := edge.actual cur.state cur.covered
  obtain ⟨launch,status,pages⟩ := cur.service.publish cur.ready he cur.state clear h.pc h.stack
    h.root h.current cur.prior cur.status cur.pages
  rw [next] at pages
  refine ⟨edge,⟨.inr (step.control cur.ready),h.skip⟩,
    ⟨next,cov,launch,status,pages,?_,k,a,rfl,h,step,rfl⟩,fun pending => pending⟩
  intro before
  have prior : PC.Before (traceWith e sig b) k :=
    fun u lt => before u (Nat.lt_succ_of_lt lt)
  exact (cur.service.scheduled cur.ready he cur.state clear h.pc h.stack h.root
    h.current cur.prior (fun i _ => prior.roles i)).2.2.1

theorem Waiting.plan (h : Waiting w e sig b online ip sp fl i a)
    (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (PC.protect (LaunchStep w e sig)) 1 i a
      (Returned w e sig b online ip sp fl) := by
  refine Live.single (I := Waiting w e sig b online ip sp fl) (G := Resume.Eligible sig) h ?_ ?_
  · intro k u _ _ now blocked
    have raised := now.inputState.ready.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) u) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    exact ⟨_,_,now.issue he clear⟩
  · intro k u _ _ now go
    have text : inText u.cpu.RIP := by rw [now.pc]; unfold inText; decide
    obtain ⟨d,v,o,r,p⟩ := SlotModel.kernelHandler he now.inputState.ready
      now.inputState.kernel.segments text go
    exact ⟨_,v,PC.detour p.trip now.skip (.inl (.inl (.enter p))) (.inl (.inl (.leave p))),
      now.pause p,p.consumes⟩

end Kernel.Proofs.Registry
