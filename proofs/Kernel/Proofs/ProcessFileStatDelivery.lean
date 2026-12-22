import Kernel.Proofs.ProcessFileStatRecord
import Kernel.Proofs.HighCertBulkPlan
import Kernel.Proofs.FamilyFilesCopyPlan
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.VisitClockCallEntry
import Kernel.Proofs.NanoTimeSlotFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessFiles.StatRecord
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c d f : PlatformState}
  {i : Fin 16} {u l : Nat} {va : Addr} {z : View}

theorem delivered (tree : UserState.Tree c.cpu.external i)
    (res : Copy32Result i va 0x204302 (view c) z)
    (matchZ : Direct.HighCert.Matches (fun _ => False) z (view d))
    (epilogue : Frame Inputs d.cpu.external f.cpu.external)
    (last : SegEnd w e sig b u d l f)
    (steps : Span e sig (KernelChecked w e sig) u d l f)
    (ok : z.regs[0] = 0)
    {bytes : List UInt8} (len : bytes.length = 32) (data : OnStack c.cpu.external bytes) :
    ProcessView.BytesAt f i va.toNat bytes := by
  have kept : Frame copy32Keep c.cpu.external f.cpu.external :=
    (copy32Frame res).trans ((matchZ.direct.mem.trans epilogue).mono fun _ hp => hp.1)
  have pages : Frame (SlotInit.pages i) c.cpu.external f.cpu.external := by
    refine kept.mono ?_
    intro q h
    have area := UserState.pages_area i q h
    refine ⟨Direct.Inputs.tables area,?_⟩
    unfold BootPT.area at area
    unfold Window
    omega
  have slots : Frame (c6iMetalLayout.slotRange i).contains d.cpu.external f.cpu.external :=
    steps.fold (fun _ x => Frame (c6iMetalLayout.slotRange i).contains
      d.cpu.external x.cpu.external) (.refl _) fun _ _ _ _ prev _ op =>
        prev.trans ((ClockRow.checkedOutside op).mono (NanoTime.slot_outside last.ready.world i))
  intro j hj
  obtain ⟨p,addr,val⟩ := res.bytes ok j (by change j < 32; omega)
  have inSlot := userByteAddress_in_slot addr
  have support : Direct.HighCert.Support (fun _ => False) p :=
    .inr ⟨Direct.UserCopy.Bulk.slot_high inSlot,
      Nat.lt_of_lt_of_le inSlot.2 (c6iMetalLayout_slotBounds i).2.1⟩
  refine ⟨true,p,(HighCert.address_pages tree pages).mpr addr,?_⟩
  exact (slots _ inSlot).trans ((matchZ.mem _ support).trans (val.trans (data _ hj)))

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
