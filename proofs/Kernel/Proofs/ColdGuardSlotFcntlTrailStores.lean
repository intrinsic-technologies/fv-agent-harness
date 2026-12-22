import Kernel.Proofs.ColdGuardSlotFcntlTrailSites
import Kernel.Proofs.LoaderBoundarySlot

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc (cell cell_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.Direct.FsRun (lm)

variable {m : Ram} {x : View} {p : Fin 16} {s d dst : Addr} {n : BitVec 16}

theorem skipsSlot (small : d.toNat < 32) (p : Fin 16) {q : Addr} (hq : ProtectedByte q) :
    ¬ Window (slotAddr (procAddr p) d).toNat 4 q := by
  have addr := slot_nat p small
  unfold Window
  rcases hq with ⟨i,h⟩ | region
  · unfold Window at h
    by_cases prior : i.val ≤ p.val <;> omega
  · omega

theorem writeWord (m : Ram) (p : Fin 16) (small : d.toNat < 32) (v : BitVec 16) :
    Frame ProtectedByte m (memStore m (slotAddr (procAddr p) d) v) := by
  have addr := slot_nat p small
  exact Frame.afterWrite _ _ _ (.refl _) (by omega) fun _ h lo hi =>
    skipsSlot small p h ⟨lo,by omega⟩

theorem writeFlag (m : Ram) (p : Fin 16) (small : d.toNat < 32) (v : BitVec 8) :
    Frame ProtectedByte m (memStore m (flagAddr p d) v) := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  exact Frame.afterWrite _ _ _ (.refl _) (by omega) fun _ h lo hi =>
    skipsSlot small p h ⟨by omega,by omega⟩

theorem writeCount (m : Ram) (ok : Valid n) :
    Frame ProtectedByte m (counted m n) := by
  have addr := ref_nat ok
  have hi := ok.2
  refine (counted_frame m ok).mono ?_
  rintro q (⟨i,role⟩ | pipes)
  · unfold Window at *
    omega
  · unfold Window
    omega

theorem push (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (m : Ram) (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 64)
    (v : Addr) : Frame ProtectedByte m (memStore m a v) := by
  have bound := area.1
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  rintro q (⟨i,role⟩ | pipes) l _
  · unfold Window at role
    omega
  · omega

theorem pushAt (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat)
    (off : Nat) (hi : off+8 ≤ 64) (m : Ram) (v : Addr) :
    Frame ProtectedByte m (memStore m (s + bump off) v) := by
  have bound := area.1
  exact push area low m _ (by rw [bump,addr_sum s off (by omega)]; omega) v

macro "fcntl_reg " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Trail.issue $site ?_ ?_ (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [Direct.Form.move,Direct.Form.xor32,Direct.Form.read8,
     shortReg,$facts,*]))

macro "fcntl_step " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine Trail.step $site (by decide +kernel) ?_ ?_ (fun _ => ?_) (fun _ => ?_)
   case refine_1 => first | rfl | (direct_regs [$facts,*]; done)
   all_goals try direct_regs [SlotModel.Form.push,SlotModel.Form.pushX,SlotModel.Form.store8,
     SlotModel.Form.store8X,Direct.Form.move,Direct.Form.xor32,Direct.Form.read8,
     shortReg,$facts,*]))

theorem save (pc : x.pc = 0x202f6d) (sp : x.regs[4] = s+56)
    (area : Inside Workspace s 64) (low : 0x1220000 ≤ s.toNat) :
    Trail 8 x (Saved s x) := by
  apply Trail.atPc pc
  fcntl_step Fcntl.ip202f6d with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 48 8 (by decide)
  · exact pushAt area low 48 (by decide) _ _
  fcntl_reg History.ip202f6e with []
  fcntl_step Fcntl.ip202f71 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 40 8 (by decide)
  · exact pushAt area low 40 (by decide) _ _
  fcntl_step Fcntl.ip202f73 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  · exact pushAt area low 32 (by decide) _ _
  fcntl_step Fcntl.ip202f75 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  · exact pushAt area low 24 (by decide) _ _
  fcntl_step Fcntl.ip202f77 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  · exact pushAt area low 16 (by decide) _ _
  fcntl_step Fcntl.ip202f79 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  · exact pushAt area low 8 (by decide) _ _
  fcntl_step Fcntl.ip202f7a with [BitVec.add_sub_cancel]
  · simpa using area.sub 0 8 (by decide)
  · exact push area low _ s ⟨Nat.le_refl _,by omega⟩ _
  apply Trail.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne.1,Ne.symm ne.2]

theorem set (pc : x.pc = 0x202f4c) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) :
    Trail 6 x (AtRet x 0x202f64 0 (setRam x.ram p x.regs[6] x.regs[1])) := by
  have safe := flag_inside p small
  apply Trail.atPc pc
  fcntl_reg History.ip202f4c with [arg]
  · exact safe.mono (fun _ => Workspace.input)
  fcntl_reg History.ip202f54 with [Direct.EntryRestore.Nic.andAl,Direct.PrepParams.byteAlu]
  fcntl_reg History.ip202f56 with [andCL,Direct.PrepParams.byteAlu]
  fcntl_reg History.ip202f59 with [Direct.PrepCert.Form.orBytes,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  fcntl_step Fcntl.ip202f5b with [arg,Direct.PrepParams.low_byte]
  · exact safe
  · exact writeFlag _ p small _
  fcntl_reg History.ip202f62 with []
  apply Trail.done
  refine ⟨rfl,by simp,?_,?_⟩
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1]
  · rfl

theorem countStep (pc : x.pc = 0x202fa3) (ok : Valid n)
    (addr : (x.regs[1] <<< 3) + 0x211d60#64 = refAddr n) :
    Trail 1 x (fun y => y.pc = 0x202faa ∧ y.regs = x.regs ∧ y.ram = counted x.ram n) := by
  apply Trail.atPc pc
  fcntl_step Fcntl.ip202fa3 with [FsRecovery.Fork.incMem32,addr]
  · exact ref_inside ok
  · exact writeCount _ ok
  exact .done ⟨rfl,rfl,rfl⟩

theorem install (pc : x.pc = 0x202fe5) (arg : x.regs[7] = procAddr p)
    (idx : x.regs[12] = dst) (small : dst.toNat < 32) :
    Trail 4 x (fun y => y.pc = 0x202ffd ∧ KeepsRegs [15] x.regs y.regs ∧
      y.ram = put x.ram p dst (x.regs[14].setWidth 16)
        ((x.regs[15].setWidth 8 &&& 2) ||| x.regs[13].setWidth 8)) := by
  apply Trail.atPc pc
  fcntl_reg History.ip202fe5 with [andR15,Direct.PrepParams.byteAlu]
  fcntl_reg History.ip202fe9 with [Direct.PrepCert.Form.orBytesX,Direct.PrepParams.byteAlu,
    Direct.PrepParams.low_byte]
  fcntl_step Fcntl.ip202fec with [store16X,arg,idx]
  · exact slot_word p small
  · exact writeWord _ p small _
  fcntl_step Fcntl.ip202ff5 with [arg,idx,Direct.PrepParams.low_byte]
  · exact flag_inside p small
  · exact writeFlag _ p small _
  apply Trail.done
  refine ⟨rfl,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne]

fcntl_trace increment from FsRun.Fcntl.increment
fcntl_trace copy from FsRun.Fcntl.copy

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
