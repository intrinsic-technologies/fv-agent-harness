import Kernel.Proofs.KeyWipeBridgeSteps
import Kernel.Proofs.HighCertTrap
import Kernel.Proofs.KeyWipeRegister
import Kernel.Proofs.KeyWipePairHistoryCore
import Kernel.Proofs.RegistryActive
import Kernel.Proofs.RoleLoaderInitial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

structure WipeCaller (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (online : Bool) (i : Nat) (a : PlatformState) : Prop where
  ready : Live.Ready w e a
  root : a.cpu.CR3 = c6iMetalLayout.kernelPml4
  segments : UserInstr.Segments a.cpu
  state : traceWith e sig b i = a
  preUser : Console.PreUser (traceWith e sig b) i
  service : Registry.ServiceInput a.cpu.external
  pages : Registry.KeyPages w online a.cpu.external
  status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i online
  initial : RoleLoader.Initial w a.cpu.external
  prior : Registry.PC.Before (traceWith e sig b) i
  journals : Journals e sig b i
  sp : a.cpu.GPR[4] = 0x123ffc8
  ret : memLoad a.cpu.external 0x123ffc8 64 = 0x20815d

theorem WipeCaller.covered (h : WipeCaller w e sig b online i a) : CoveredPrefix e sig b i :=
  fun k less gap => h.preUser k less (gap_at_user gap)

structure WipeLaunch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (online : Bool) (i : Nat) (a : PlatformState) : Prop where
  scheduled : Registry.Scheduled w e sig b online i a
  pc : a.cpu.RIP = 0x20815d
  sp : a.cpu.GPR[4] = 0x123ffd0
  initial : RoleLoader.Initial w a.cpu.external
  prior : Registry.PC.Before (traceWith e sig b) i
  journals : Journals e sig b i

structure WipeEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (online : Bool) (i : Nat) (a : PlatformState) : Prop
    extends WipeCaller w e sig b online i a where
  pc : a.cpu.RIP = 0x208c49

theorem WipeCaller.advance {P : Check} (h : WipeCaller w e sig b online i a)
    (path : Span e sig (Registry.PC.protect P) i a j c)
    (checks : ∀ {k u v out}, P k u v out → u.cpu.CPL = 0 ∧ WipeCpu u.cpu v.cpu ∧
      out.mmioWrites = [] ∧ EgressRun.RegisterStep e sig k u v out ∧ Clean e sig k u v out)
    (ready : Live.Ready w e c) (frame : Frame (Resume.StableByte w) a.cpu.external c.cpu.external) :
    Registry.Scheduled w e sig b online j c ∧ RoleLoader.Initial w c.cpu.external ∧
      Registry.PC.Before (traceWith e sig b) j ∧ Journals e sig b j ∧ WipeCpu a.cpu c.cpu := by
  have hw := h.ready.cpu.world
  have cpu : WipeCpu a.cpu c.cpu := path.fold (fun _ s => WipeCpu a.cpu s.cpu) (.refl _)
    (fun _ _ _ _ prev _ step => prev.trans (checks step.1).2.1)
  obtain ⟨_,next,atK⟩ := path.traced h.state h.covered
  have svc := h.service.stable hw frame
  have flag : Registry.sameFlag a.cpu.external c.cpu.external :=
    .frame (frame.mono fun _ hp => Inputs.stable hw (Registry.scheduler_inputs (.inr (.inr (.inl hp)))))
  refine ⟨⟨.ofLive ready ⟨svc.memory.image.boot,.inl (cpu.root.trans h.root)⟩,
    ⟨.inl ready.cpu.core.cs,ready.context.ss,h.segments.transfer cpu.ds cpu.es cpu.fs cpu.gs⟩,
    next,h.preUser.through ?_,svc,h.pages.stable hw frame,
    Registry.online_through h.status h.state h.covered h.ready.dma path
      (fun _ _ _ _ step => ⟨(checks step.1).2.2.1,(checks step.1).2.2.2.1⟩) flag⟩,
    h.initial.stable hw frame,h.prior.through h.state h.covered path,
    h.journals.span h.state path (fun step _ => (checks step.1).2.2.2.2),cpu⟩
  intro k lo hi
  rw [(checks (atK k lo hi).1).1]
  decide

theorem WipeEntry.returned (h : WipeEntry w e sig b online i a)
    (done : WipeReturned w e sig i a j c) : WipeLaunch w e sig b online j c := by
  obtain ⟨after,initial,prior,journals,_⟩ := h.advance done.protectedSteps
    (fun chk => ⟨chk.cpu.1,chk.cpu.2,chk.tracked.quiet.2.2,chk.register,.wipeStep chk⟩) done.ready done.frame
  exact ⟨after,done.pc,done.sp,initial,prior,journals⟩

theorem WipeEntry.plan (h : WipeEntry w e sig b online i a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (WipeCheck w e sig) 6 i a
      (fun j c => WipeReturned w e sig i a j c ∧ WipeLaunch w e sig b online j c) :=
  (wipePlan he h.ready h.pc h.sp h.ret).weaken fun done => ⟨done,h.returned done⟩

end Kernel.Proofs.Direct.KeyHandoff
