import Kernel.Proofs.SysTransitionParkStores
import Kernel.Proofs.SlotTameTrack
import Kernel.Proofs.PrepQuietReadOffset
import Kernel.Proofs.PrepQuietReadDescriptor
import Kernel.Proofs.PrepQuietReadKind
import Kernel.Proofs.PrepQuietReadReturns

stack_read SysRead.success
stack_read SysRead.return_value

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open DwordCompare.Write
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View}

theorem storeOK {a : Addr} {n : Nat} {v : BitVec n}
    (away : ∀ i, i < n/8 → ¬ K (a + BitVec.ofNat 64 i)) :
    ∀ p b, (p,b) ∈ (Write.store a v).journal → ¬ K p := by
  intro p b mem
  obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  exact away i hi

theorem offset_away (j : Fin 128) (i : Nat) (hi : i < 8) :
    ¬ ParkKeep (openFileAddr KernelLinkMap.pinned j.val + 16 + BitVec.ofNat 64 i) := by
  have base := Direct.FsRecovery.reference_nat j.isLt
  have f : (openFileAddr KernelLinkMap.pinned j.val + 16).toNat =
      (openFileAddr KernelLinkMap.pinned j.val).toNat + 16 := addr_sum _ 16 (by omega)
  have g := addr_sum (openFileAddr KernelLinkMap.pinned j.val + 16) i (by omega)
  exact ParkKeep.not_offset j.isLt hi (by omega)

theorem ip2026f6_tame : StackCopy.Tame 0x2026f6 (addReg64 0x49 3 (.sib 12 none 0 (.d8 16))) :=
  StackCopy.tame_auto SysRead.ip2026f6 rfl StackCopy.mxField_rfl

theorem update_offset (pc : x.pc = 0x2026f6) (area : Inside Workspace (x.regs[12]+16) 8)
    (away : ∀ i, i < 8 → ¬ ParkKeep (x.regs[12] + 16 + BitVec.ofNat 64 i)) :
    HighCert.ATrackT C ParkKeep D J 1 x (fun y => y.pc = 0x2026fb ∧ y.regs = x.regs ∧
      y.ram = memStore x.ram (x.regs[12]+16) (memLoad x.ram (x.regs[12]+16) 64 + x.regs[3])) := by
  apply HighCert.ATrackT.atPc pc
  refine HighCert.ATrackT.issue SysRead.ip2026f6 rfl ?_ ?_ ip2026f6_tame (fun _ => ?_)
  · direct_regs [addReg64,Direct.Form.add_value]
    exact area
  · intro sample
    direct_regs [addReg64,Direct.Form.add_value]
    exact storeOK away
  · direct_regs [addReg64,Direct.Form.add_value]
    exact .done ⟨rfl,rfl,rfl⟩

theorem park_kstack (p : Addr) (hp : ParkKeep p) : ¬ StackCopy.KStack p := by
  have := hp.bounds
  unfold StackCopy.KStack
  omega

theorem advance_tame {y : View} {s ret : Addr} {j : Fin 128}
    (h : SysRead.Caller s ret x) (st : SysRead.Stack s) (pc : y.pc = 0x2026f6)
    (sp : y.regs[4] = s) (words : Direct.UserCopy.Words (s+8) ret x y.ram)
    (ptr : y.regs[12] = openFileAddr .pinned j.val) :
    HighCert.ATrackT C ParkKeep D J 11 y (fun z => SysRead.Returned s ret y.regs[3] x z ∧
      z.ram = memStore y.ram (openFileAddr .pinned j.val+16)
        (memLoad y.ram (openFileAddr .pinned j.val+16) 64 + y.regs[3])) := by
  have area : Inside Workspace (y.regs[12]+16) 8 := by
    rw [ptr]
    exact (SysRead.record_area j).sub 16 8 (by decide)
  have away : ∀ i, i < 8 → ¬ ParkKeep (y.regs[12] + 16 + BitVec.ofNat 64 i) := by
    rw [ptr]
    exact offset_away j
  refine HighCert.ATrackT.bind (k := 10) (update_offset pc area away) ?_
  rintro u ⟨ip,regs,mem⟩
  rw [ptr] at mem
  have saved : Direct.UserCopy.Words (s+8) ret x u.ram := by
    have lo := st.lo
    have hi := st.hi
    have addr : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
    have recAddr := Direct.FsRecovery.reference_nat j.isLt
    have field : (openFileAddr .pinned j.val+16).toNat =
        (openFileAddr .pinned j.val).toNat + 16 := addr_sum _ 16 (by omega)
    refine UserCopy.Words.frame words h.upper ?_
    rw [mem]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    unfold Window at hp
    omega
  have tail := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.return_value (y := u) h
    (by rw [regs,sp]) saved (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.success ip)
  refine (HighCert.ATrackT.ofStack tail park_kstack).weaken ?_
  rintro z ⟨back,ram⟩
  rw [regs] at back
  exact ⟨back,ram.trans mem⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
