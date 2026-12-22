import Kernel.Proofs.NicAdminReady
import Kernel.Proofs.FlowCertSubmitPlan
import Kernel.Proofs.FlowCertProtectedCalls
import Kernel.Proofs.FlowCertWire

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Registry
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b c : PlatformState} {i j : Nat} {r : Regs} {ret : Addr}

theorem readyThrough (h : NicBar.Ready w e b) (live : Live.Ready w e c)
    (path : Span e sig (Guarded w e sig) i b j c)
    (tables : Frame BootPT.area b.cpu.external c.cpu.external)
    (back : DmaBacked c.cpu.external) : NicBar.Ready w e c :=
  NicAdmin.ready_flow h live (path.map fun _ _ _ _ _ g => g.1) back tables

structure SubmitRss (w : InitialWorld) (e : PlatformEnv) (r : Regs) (ret : Addr)
    (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  zero : RssZero c.cpu.external
  saved : SubmitSaved r ret c.cpu.external
  regs : KeepsRegs [0,1,2,4,6,7] b.cpu.GPR c.cpu.GPR
  frame : Frame (fun p => Resume.StableByte w p ∧ queueOutside p) b.cpu.external c.cpu.external
  entry : ∃ d, QueueCleared w e b d ∧ QueueEntry w e d c ∧ Frame AdminInput d.cpu.external c.cpu.external

theorem SubmitRss.command (post : SubmitRss w e r ret b c) (k : Nat) (hk : k < 64) :
    peek c.cpu.external ((view c).reg 7 + BitVec.ofNat 64 k) = some queueBytes[k]! := by
  obtain ⟨_,_,call,_⟩ := post.entry
  exact call.command k hk

theorem submitRssPlan (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (quiet : AdminQuiet b) (pc : b.cpu.RIP = 0x209fb0) (ax : b.cpu.GPR[0] = 0) (cx : b.cpu.GPR[1] = 0)
    (sp : b.cpu.GPR[4] = 0x123fdf0) (bp : b.cpu.GPR[5] = 0x123fe80)
    (saved : SubmitSaved r ret b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (4*128+19) i b
      (fun _ c => SubmitRss w e r ret b c) := by
  apply (queueClearSetupProtected (i := i) (sig := sig) he h.toReady quiet h.dmaBacked
    pc ax cx sp bp).history.weaken
  rintro j c ⟨path,_,zero,back,d,clear,call,admin⟩
  have frame : Frame (fun p => Resume.StableByte w p ∧ queueOutside p)
      b.cpu.external c.cpu.external :=
    Frame.trans (clear.stable.mono fun _ hp => hp.1) call.frame
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (by simp [Inputs,hp]),?_⟩
    unfold BootPT.area at hp
    unfold queueOutside Window
    omega
  refine ⟨readyThrough h call.live (path.map fun _ _ _ _ _ g => g.1) tables back,
    zero,saved.frame (frame.mono ?_),KeepsRegs.trans (clear.regs.mono ?_) call.regs,
    frame,d,clear,call,admin⟩
  · intro p hp
    unfold Window at hp
    refine ⟨Inputs.stable h.cpu.world (.inl ?_),?_⟩
    · unfold Workspace
      omega
    · unfold queueOutside Window
      omega
  · simp

theorem SubmitRx.rssPlan (rx : SubmitRx w e a b) (he : EnvValid c6iMetalLayout e)
    (quiet : AdminQuiet b) (sp : a.cpu.GPR[4] = 0x123fdf0) (bp : a.cpu.GPR[5] = 0x123fe80)
    (saved : SubmitSaved r ret a.cpu.external) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) (4*128+19) i b
      (fun _ c => SubmitRss w e r ret b c) := by
  refine submitRssPlan he rx.ready quiet rx.pc rx.ax rx.cx
    ((rx.regs 4 (by decide) (by decide)).trans sp)
    ((rx.regs 5 (by decide) (by decide)).trans bp) (saved.frame (rx.frame.mono ?_))
  intro p hp
  apply Inputs.stable rx.ready.cpu.world
  left
  unfold Workspace
  unfold Window at hp
  omega

end Kernel.Proofs.Direct.FlowCert
