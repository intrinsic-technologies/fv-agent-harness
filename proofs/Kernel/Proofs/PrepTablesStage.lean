import Kernel.Proofs.PrepTablesAfter
import Kernel.Proofs.PrepJoinEarly
import Kernel.Proofs.PrepNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot
open PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s : GrubBoot.State}

theorem AtBoundary.ofEarly (h : Early.Ready w l orig e hw z s) :
    AtBoundary true w l orig e hw z s :=
  ⟨h.boundary,h.ctx,h.safe,h.stable,h.fetch,h.returned,h.vector,h.pci,h.upper,h.bank,h.df,h.flags⟩

theorem AtBoundary.toEarly (h : AtBoundary true w l orig e hw z s) :
    Early.Ready w l orig e hw z s :=
  ⟨h.boundary,h.ctx,h.safe,h.stable,h.fetch,h.returned,h.vector,h.pci,h.upper,h.bank,h.df,h.flags⟩

theorem Op.stage (op : Op) (he : EnvValid c6iMetalLayout e)
    (h : Early.Ready w l orig e hw z s) (ip : s.cpu.RIP = op.pc)
    (guard : op.Guard s.cpu) (sw : op.Switch s.cpu) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      AtBoundary op.early w l orig e hw (op.update z) t ∧
      t.cpu.RIP = op.dest ∧ t.cpu.GPR = s.cpu.GPR ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) (op.memory s.cpu.external) t.cpu.external ∧
      t.cpu.RFLAGS = s.cpu.RFLAGS) := by
  let I := fun u : GrubBoot.State => Early.Ready w l orig e hw z u ∧
    Early.Matches (PrepCert.project s.cpu) (PrepCert.project u.cpu)
  refine Stage.interruptible I ⟨h,Early.Matches.refl _⟩ (fun cur => cur.1.safe) ?_ ?_
  · rintro u ⟨ready,same⟩ a clear
    obtain ⟨move,next,rest⟩ :=
      op.advance he h.stable ip guard sw (AtBoundary.ofEarly ready) same a clear
    exact ⟨op.next u a,move,next.safe,next,rest⟩
  · rintro u ⟨ready,same⟩ a b pending
    have active : terminal u = false := op.active (same.pc.trans ip)
    obtain ⟨v,t,enter,ok,leave,safe,hb,ctx,r,clear⟩ :=
      PrepNmi.roundtrip he ready.boundary ready.safe ready.ctx active a b pending
    exact ⟨v,t,enter,ok,leave,⟨ready.resume r hb ctx safe,same.resume r⟩,clear⟩

theorem lgdt_stage (he : EnvValid c6iMetalLayout e)
    (h : Early.Ready w l orig e hw z s) (ip : s.cpu.RIP = 0x2001f1) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Early.Ready w l orig e hw z t ∧ t.cpu.RIP = 0x2001f8 ∧ t.cpu.GPR = s.cpu.GPR ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  apply (Op.lgdt.stage he h ip trivial (by intro eq; cases eq)).weaken
  rintro t ⟨post,pc,regs,mem,_⟩
  exact ⟨post.toEarly,pc,regs,mem⟩

theorem ltr_stage (he : EnvValid c6iMetalLayout e)
    (h : Early.Ready w l orig e hw z s) (ip : s.cpu.RIP = 0x200251)
    (ax : s.cpu.GPR[0].setWidth 16 = 0x30) (tags : SystemTags s.cpu.TR)
    (task : Available s.cpu.external) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Early.Ready w l orig e hw {z with TR := DescriptorRead.ktr} t ∧
      t.cpu.RIP = 0x200254 ∧ t.cpu.GPR = s.cpu.GPR ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) (markBusy s.cpu.external) t.cpu.external) := by
  apply (Op.ltr.stage he h ip ⟨ax,tags,task⟩ (by intro eq; cases eq)).weaken
  rintro t ⟨post,pc,regs,mem,_⟩
  exact ⟨post.toEarly,pc,regs,mem⟩

theorem lldt_stage (he : EnvValid c6iMetalLayout e)
    (h : Early.Ready w l orig e hw z s) (ip : s.cpu.RIP = 0x200257)
    (ax : s.cpu.GPR[0].setWidth 16 = 0) (tags : SystemTags s.cpu.LDTR) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Early.Ready w l orig e hw {z with LDTR := mkNullSeg false} t ∧
      t.cpu.RIP = 0x20025a ∧ t.cpu.GPR = s.cpu.GPR ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  apply (Op.lldt.stage he h ip ⟨ax,tags⟩ (by intro eq; cases eq)).weaken
  rintro t ⟨post,pc,regs,mem,_⟩
  exact ⟨post.toEarly,pc,regs,mem⟩

theorem lidt_stage (he : EnvValid c6iMetalLayout e)
    (h : Early.Ready w l orig e hw z s) (ip : s.cpu.RIP = 0x2002df)
    (tr : s.cpu.TR = DescriptorRead.ktr) (installed : PrepNmi.Installed false s.cpu.external) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Permanent w l orig e hw {z with IDTR := PrepNmi.idtr false} t ∧
      t.cpu.RIP = 0x2002e6 ∧ t.cpu.GPR = s.cpu.GPR ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  apply (Op.lidt.stage he h ip trivial (fun _ => ⟨tr,installed⟩)).weaken
  rintro t ⟨post,pc,regs,mem,_⟩
  exact ⟨post,pc,regs,mem⟩

end Kernel.Proofs.Direct.PrepTables
