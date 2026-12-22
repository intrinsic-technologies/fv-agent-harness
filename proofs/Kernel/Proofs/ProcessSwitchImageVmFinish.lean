import Kernel.Proofs.ProcessSwitchImageVmContext
import Kernel.Proofs.ProcessSwitchImageVmExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.VmImage
open SlotModel.ProcessRun.Family
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem tail (sweep : Sweep) (cleanup : Cleanup) : Tail := by
  intro w e sig b k i ip j a n cut other inode ordinary words first
  obtain ⟨_,_,_,here,_,_,_⟩ := cut.history
  have hb := here.boot
  refine (image sweep cut other inode ordinary).bind ?_
  rintro l c ⟨img,fr⟩
  obtain ⟨_,load⟩ := img.loadPages cut hb
  refine (withReads (Q := ExecLoadOutcome w e sig b i j a n) hb.1 load).bind ?_
  rintro t d ⟨done|failed,mem⟩
  · obtain ⟨_,context⟩ := done.contextPages cut words
    refine (withReads (Q := ExecFreshVisit w e sig b k i) hb.1 context).weaken ?_
    rintro r f ⟨fresh,last⟩
    exact ⟨approachFresh fresh.toExecFreshReady,
      fun bad => absurd (fresh.runnable.symm.trans bad) (by decide),
      fun v ne _ => ⟨(fresh.survivors v ne).mono fun _ hp => hp.survivor,
        (((first.trans fr).trans mem).trans last) v ne,
        (fresh.survivors v ne).mono (fun _ hp => .inl (.inr (.inl hp))),
        emptyOwner fresh.unowned⟩⟩
  exact failedPlan cleanup failed cut hb words ((first.trans fr).trans mem)

end Kernel.Proofs.Direct.ProcessSwitch.VmImage
