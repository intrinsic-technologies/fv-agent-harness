import Kernel.Proofs.FamilyFilesDentsEntry
import Kernel.Proofs.VisitRefusalFramed

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked Safe.routeGetdents64
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked Safe.tail2083d2
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked getdentsTail
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked getdentsAbove
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked getdentsSlot
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked getdentsNotDir
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked getdentsShort

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed Safe.routeGetdents64
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed Safe.tail2083d2
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed getdentsTail
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed getdentsAbove
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed getdentsSlot
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed getdentsNotDir
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed getdentsShort

theorem dentsRefused (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Framed.Proof 4 ⟨0x2043b0,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  have check := Framed.getdentsCheck rs fl m i proc
  rw [cap] at check
  apply AvoidCert.bind (k := 2) check
  rintro _ rfl
  change Framed.Proof 2 ⟨0x204595,rs,(cmpSpec 0#32 0).store fl,m⟩ _
  exact Framed.getdentsTail rs _ m sp word

theorem dentsDenied [Kernel.Proofs.NetworkConfig] {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}
    (o : SysTransition.Origin s j i ip x) (nr : regRax (s j).cpu = 11)
    (cap : field (s j) i lm.procFsCapOff = 0) :
    Framed.Proof (162 + ((9 + 10) + (2 + (4 + 14)))) x
      (SysTransition.Answer i x 0xfffffffffffffff3) := by
  apply AvoidCert.bind (SysTransition.Driver.Framed.LoaderBoundary.protectedOrigin o)
  intro y f
  have num : SysTransition.number y = 11 := (f.user _ o.regs).1.trans nr
  have route : SysTransition.Driver.Framed.Safe.Route 0x2082af 0x2083d2
      (SysTransition.number y) 10 := num.symm ▸ Framed.Safe.routeGetdents64
  apply AvoidCert.bind
    (SysTransition.Driver.Framed.Safe.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply AvoidCert.bind (Framed.Safe.tail2083d2 h.pc (h.toArgs.toHeld.stack f.toCaller))
  rintro u ⟨pc,regs,mem,_⟩
  have keep : KeepsRegs [0,1,2,6,8,9] y.regs u.regs := regs ▸ h.toArgs.restored
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have ram : u.ram = SysTransition.pushed y := mem.trans h.mem
  have word : memLoad u.ram 0x123ff18 64 = 0x200cae := by
    rw [ram,← f.spAt]
    exact f.toCaller.returnWord
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [ram]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply AvoidCert.bind (AvoidCert.atPc pc
    (dentsRefused u.regs u.flags u.ram i
      ((keep 7 (by decide) (by decide)).trans f.proc) sp word capWord))
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  have rej : SysTransition.Rejected y 0x200cae 0xfffffffffffffff3 v := by
    refine ⟨d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),same,
      d.memory.trans ram⟩
    rw [d.sp,f.spAt]
    rfl
  exact SlotModel.VisitRefusal.Framed.Safe.Rejected.answer rej f o (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
