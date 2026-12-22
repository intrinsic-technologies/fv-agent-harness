import Kernel.Proofs.PrepTablesSelectors
import Kernel.Proofs.PrepJoinEarlySites
import Kernel.Proofs.PrepJoinIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepTables

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot
open PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {s : GrubBoot.State}

theorem task_stage (he : EnvValid c6iMetalLayout e)
    (h : Early.Ready w l orig e hw z s) (ip : s.cpu.RIP = 0x20024d)
    (tr : SystemTags s.cpu.TR) (ld : SystemTags s.cpu.LDTR) (task : Available s.cpu.external) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Early.Ready w l orig e hw {z with TR := DescriptorRead.ktr, LDTR := mkNullSeg false} t ∧
      t.cpu.RIP = 0x20025a ∧
      Frame (fun p => ¬ PrepNmi.Scratch true p) (markBusy s.cpu.external) t.cpu.external) := by
  have tagTR : SystemTags z.TR := by
    have eq : s.cpu.TR = z.TR := congrArg (·.TR) h.stable
    rw [← eq]
    exact tr
  have tagLD : SystemTags z.LDTR := by
    have eq : s.cpu.LDTR = z.LDTR := congrArg (·.LDTR) h.stable
    rw [← eq]
    exact ld
  refine (h.issue he Early.ip20024d ip trivial (fun _ => ⟨?_,trivial⟩)).bind ?_
  · change inText (BitVec.add s.cpu.RIP 4#64)
    rw [ip]
    unfold inText; decide
  rintro u ⟨hu,q,mov⟩
  refine (ltr_from_mov (x := PrepCert.project s.cpu) (q := q) he hu ip tagTR task mov).bind ?_
  rintro v ⟨hv,pv,mem⟩
  refine (hv.issue he Early.ip200254 pv trivial (fun _ => ⟨?_,trivial⟩)).bind ?_
  · change inText (BitVec.add v.cpu.RIP 3#64)
    rw [pv]
    unfold inText; decide
  rintro r ⟨hr,k,zero⟩
  apply (lldt_from_xor (x := PrepCert.project v.cpu) (q := k) he hr pv tagLD zero).weaken
  rintro t ⟨ht,pt,last⟩
  exact ⟨ht,pt,mem.trans last⟩

end Kernel.Proofs.Direct.PrepTables
