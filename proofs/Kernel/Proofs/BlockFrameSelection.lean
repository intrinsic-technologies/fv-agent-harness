import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.FsRunTransfer
import Kernel.Proofs.ProcessPipeCall

namespace Kernel.Proofs.Direct.BlockFrame
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind ofObj)
open ProcessPipeCall
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {i : Slot} {j t : Nat}

theorem Same.slot (frame : Same s i j t) (d : Fin 32) :
    slotNumber (s t).cpu.external i d = slotNumber (s j).cpu.external i d := by
  rw [FsRun.slot_read,FsRun.slot_read]
  exact frame.index d

theorem Same.row (frame : Same s i j t) {d : Fin 32} {o : Fin 128}
    (num : slotNumber (s j).cpu.external i d = o.val + 1) :
    ofKind (s t).cpu.external o.val = ofKind (s j).cpu.external o.val ∧
    ofObj (s t).cpu.external o.val = ofObj (s j).cpu.external o.val := by
  obtain ⟨tag,obj⟩ := frame.fields d o ((FsRun.slot_read _ _ _).symm.trans num)
  unfold FsRun.fileKind at tag
  unfold FsRun.object at obj
  rw [Nat.add_sub_cancel] at tag obj
  obtain ⟨kt,ot⟩ := ProcessPipeCall.fields (s t).cpu.external o
  obtain ⟨kj,oj⟩ := ProcessPipeCall.fields (s j).cpu.external o
  exact ⟨BitVec.eq_of_toNat_eq (kt.trans (tag.trans kj.symm)),
    BitVec.eq_of_toNat_eq (ot.trans (obj.trans oj.symm))⟩

theorem Same.selection (frame : Same s i j t) (fd : Addr) (p : Rings.Pipe) (wr : Bool) :
    selected (s j).cpu.external i fd p wr ↔ selected (s t).cpu.external i fd p wr := by
  constructor
  · rintro ⟨d,o,eq,num,tag,obj⟩
    obtain ⟨k,v⟩ := frame.row (o := o) num
    exact ⟨d,o,eq,(frame.slot d).trans num,k.trans tag,by rw [v]; exact obj⟩
  rintro ⟨d,o,eq,num,tag,obj⟩
  have old := (frame.slot d).symm.trans num
  obtain ⟨k,v⟩ := frame.row (o := o) old
  exact ⟨d,o,eq,old,k.symm.trans tag,by rw [← v]; exact obj⟩

theorem Same.continuous (frame : Same s i j t) {p : Rings.Pipe} {wr : Bool}
    (ep : Endpoint s i j p wr) : Transport.bootPipe link s t p.val := by
  obtain ⟨boot,d,o,_,⟨num,_⟩,kind,obj⟩ := ep
  have id : FsRun.object (s j).cpu.external (o.val+1) = p.val := by
    unfold FsRun.object
    rw [Nat.add_sub_cancel]
    exact obj
  rw [← id] at boot ⊢
  refine frame.boot d o num ?_ boot
  unfold FsRun.fileKind
  rw [Nat.add_sub_cancel,kind]
  cases wr <;> decide

theorem Same.endpoint (frame : Same s i j t) (user : User s j i) (jt : j ≤ t)
    (bal : FsRun.Balanced (s j).cpu.external) (p : Rings.Pipe) (wr : Bool) :
    Endpoint s i j p wr ↔
      selected (s t).cpu.external i (s j).cpu.GPR[7] p wr ∧ Transport.bootPipe link s t p.val := by
  constructor
  · exact fun ep => ⟨(frame.selection _ p wr).mp (selectedOfEndpoint ep),frame.continuous ep⟩
  rintro ⟨sel,boot⟩
  exact endpointOfSelected (FsRun.boot_before user.1 jt boot) bal ((frame.selection _ p wr).mpr sel)

end Kernel.Proofs.Direct.BlockFrame
