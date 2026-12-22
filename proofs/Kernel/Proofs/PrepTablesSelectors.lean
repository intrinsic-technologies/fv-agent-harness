import Kernel.Proofs.PrepTablesStage
import Kernel.Proofs.PrepJoinSelectors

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
variable {z : X86.State Unit} {s : GrubBoot.State} {x : View} {q : Sample}

theorem ltr_from_mov (he : EnvValid c6iMetalLayout e) (h : Early.Ready w l orig e hw z s)
    (ip : x.pc = 0x20024d) (tr : SystemTags z.TR) (task : Available x.ram)
    (mov : Early.Matches (((Selectors.movAx 0x30).eval x q).apply x) (PrepCert.project s.cpu)) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Early.Ready w l orig e hw {z with TR := DescriptorRead.ktr} t ∧
      t.cpu.RIP = 0x200254 ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) (markBusy x.ram) t.cpu.external) := by
  have ax : s.cpu.GPR[0].setWidth 16 = 0x30 := by
    have regs : s.cpu.GPR = ((Selectors.movAx 0x30).eval x q).regs := mov.regs
    rw [regs]
    exact Selectors.movAx_value _ _ _
  have tags : s.cpu.TR = z.TR := congrArg (·.TR) h.stable
  have kept : Available s.cpu.external := by
    apply task.frame
    apply mov.mem.mono
    intro p hp hit
    exact (Nat.not_lt_of_le hit.range.1) (Nat.lt_of_lt_of_le hp.2 (by decide))
  have next : x.pc + 4 = 0x200251 := by rw [ip]; rfl
  have pc : s.cpu.RIP = 0x200251 := mov.pc.trans next
  apply (ltr_stage he h pc ax (tags.symm ▸ tr) kept).weaken
  rintro t ⟨post,pt,_,mem⟩
  have prior : Frame (fun p => ¬ PrepNmi.Scratch true p)
      (markBusy x.ram) (markBusy s.cpu.external) :=
    mov.mem.storeBoth 0x1200030 (encodeBusyTssDescLo 0x1202000)
  exact ⟨post,pt,prior.trans mem⟩

theorem lldt_from_xor (he : EnvValid c6iMetalLayout e) (h : Early.Ready w l orig e hw z s)
    (ip : x.pc = 0x200254) (ld : SystemTags z.LDTR)
    (zero : Early.Matches ((Selectors.xorAx.eval x q).apply x) (PrepCert.project s.cpu)) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Early.Ready w l orig e hw {z with LDTR := mkNullSeg false} t ∧
      t.cpu.RIP = 0x20025a ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) x.ram t.cpu.external) := by
  have ax : s.cpu.GPR[0].setWidth 16 = 0 := by
    have regs : s.cpu.GPR = (Selectors.xorAx.eval x q).regs := zero.regs
    rw [regs]
    exact Selectors.xorAx_value _ _
  have tags : s.cpu.LDTR = z.LDTR := congrArg (·.LDTR) h.stable
  have next : x.pc + 3 = 0x200257 := by rw [ip]; rfl
  have pc : s.cpu.RIP = 0x200257 := zero.pc.trans next
  apply (lldt_stage he h pc ax (tags.symm ▸ ld)).weaken
  rintro t ⟨post,pt,_,mem⟩
  exact ⟨post,pt,zero.mem.trans mem⟩

end Kernel.Proofs.Direct.PrepTables
