import Kernel.Proofs.PrepNmiIdt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepNmiIdt
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open PrepJoin PrepJoin.Early PrepNmi.Idt

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {l : GrubBoot.Loader} {orig : Ram} {e : PlatformEnv}
variable {hw : GrubBoot.Hardware} {z : X86.State Unit} {s : GrubBoot.State}

theorem activateRsp (he : EnvValid c6iMetalLayout e) (h : Ready w l orig e hw z s)
    (ip : s.cpu.RIP = 0x20026b) (zero : Direct.Bytes s.cpu.external 0x1201000 4096 (fun _ => 0))
    (tr : s.cpu.TR = DescriptorRead.ktr) (ist : WordAt s.cpu.external 0x120202c 0x1209000) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      PrepTables.Permanent w l orig e hw {z with IDTR := PrepNmi.idtr false} t ∧
      t.cpu.RIP = 0x2002e6 ∧ t.cpu.GPR[4] = 0x1240000 ∧
      (∀ m : Ram, Frame (Window 0x1201000 4096) (Descriptors.tables m) t.cpu.external) ∧
      Frame (fun p => ¬ Window 0x1201000 4096 p ∧ ¬ PrepNmi.Scratch true p)
        s.cpu.external t.cpu.external) := by
  have seq := build (x := PrepCert.project s.cpu) ip zero
  apply (seq.lift he h (.refl _)).bind
  rintro u ⟨ready,y,out,same⟩
  have ht : u.cpu.TR = DescriptorRead.ktr :=
    (congrArg (fun b : X86.State Unit => b.TR) (ready.stable.trans h.stable.symm)).trans tr
  have gates : Complete u.cpu.external :=
    out.gates.frame (same.mem.mono fun _ hp => off_stack hp)
  have outside : Frame (fun p => ¬ written p ∧ ¬ PrepNmi.Scratch true p)
      s.cpu.external u.cpu.external :=
    (out.frame.mono fun _ hp => hp.1).trans (same.mem.mono fun _ hp => hp.2)
  have pointer := ist.frame outside (by
    have region : ∀ j : Fin 8,
        let a := (0x120202c : Addr) + BitVec.ofNat 64 j.val
        ¬ written a ∧ ¬ PrepNmi.Scratch true a := by
      unfold written PrepNmi.Scratch PrepNmi.top
      decide
    exact fun j hj => region ⟨j,hj⟩)
  have installed := gates.installed ready.ctx.tables.installed pointer
  apply (PrepTables.lidt_stage he ready (same.pc.trans out.pc) ht installed).weaken
  rintro t ⟨perm,dest,regs,mem⟩
  refine ⟨perm,dest,?_,fun m => (gates.tables m).trans (mem.mono fun _ hp => off_stack hp),?_⟩
  · rw [regs]
    exact ready.ctx.rsp rfl
  · refine Frame.trans (outside.mono ?_) (mem.mono fun _ hp => hp.2)
    intro p hp
    refine ⟨fun hit => hp.1 ?_,hp.2⟩
    unfold Window
    unfold written at hit
    omega

end Kernel.Proofs.Direct.PrepNmiIdt
