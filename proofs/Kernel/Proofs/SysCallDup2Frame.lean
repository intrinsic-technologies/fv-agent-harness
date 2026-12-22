import Kernel.Proofs.SysCallDup2Journal
import Kernel.Proofs.FsSyscallCloseClear
import Kernel.Proofs.ColdGuardSlotDup2

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Stack file flags slot_nat flag_nat slot_word flag_inside)
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (small32)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s sp : Addr} {x : View}

def frame (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore x.ram
    (s+32) x.regs[5]) (s+24) x.regs[15]) (s+16) x.regs[14]) (s+8) x.regs[12]) s x.regs[3]

structure Pushed (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x202e41
  sp : y.regs[4] = s
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = frame s x

theorem stackArea (h : Stack sp) : Inside Workspace (sp-40) 40 ∧ 0x1220000 ≤ (sp-40).toNat := by
  unfold Stack at h
  have eq : (sp-40).toNat = sp.toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 40 ≤ sp.toNat; omega))]
    rfl
  exact ⟨⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩,by omega⟩

theorem avoidStack (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 40) (v : Addr) :
    Avoids ReleaseAll (Write.store a v).journal := by
  have bound := area.1
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,role⟩ | ⟨q,_,used⟩)
    · have := j.isLt
      unfold Window at hp role
      omega
    · have := q.isLt
      unfold BootRow Window at hp used
      omega

theorem avoidStackAt (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat)
    (off : Nat) (hi : off+8 ≤ 40) (v : Addr) :
    Avoids ReleaseAll (Write.store (s + bump off) v).journal := by
  have bound := area.1
  exact avoidStack area low _ (by rw [bump,addr_sum s off (by omega)]; omega) v

theorem pushes (pc : x.pc = 0x202e36) (sp : x.regs[4] = s+40)
    (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 6 x (Pushed s x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202e36 rfl unchanged) with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  · exact avoidStackAt area low 32 (by decide) _
  slot_avoid_step (mark _ _ ip202e37 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202e3a rfl unchanged) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  · exact avoidStackAt area low 24 (by decide) _
  slot_avoid_step (mark _ _ ip202e3c rfl unchanged) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  · exact avoidStackAt area low 16 (by decide) _
  slot_avoid_step (mark _ _ ip202e3e rfl unchanged) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  · exact avoidStackAt area low 8 (by decide) _
  slot_avoid_step (mark _ _ ip202e40 rfl unchanged) with [BitVec.add_sub_cancel]
  · simpa using area.sub 0 8 (by decide)
  · exact avoidStack area low s ⟨Nat.le_refl _,by omega⟩ _
  apply AvoidCert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro j hj ne
  simp at ne
  simp [Ne.symm ne.1,Ne.symm ne.2]

structure Loaded (s : Addr) (x : View) (p : Fin 16) (y : View) : Prop where
  pc : y.pc = 0x202e54
  sp : y.regs[4] = s
  ax : y.regs[0] = x.regs[6]
  bx : y.regs[3] = (file x.ram p x.regs[6]).setWidth 64
  r14 : y.regs[14] = (flags x.ram p x.regs[6]).setWidth 64
  keep : KeepsRegs [0,3,4,5,14] x.regs y.regs
  ram : y.ram = frame s x

theorem frame_frame (area : Inside Workspace s 40) (x : View) :
    Frame (fun a => ¬ Window s.toNat 40 a) x.ram (frame s x) := by
  have bound := area.1
  unfold frame
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

theorem frame_file {fd : Addr} (area : Inside Workspace s 40) (lo : 0x1220000 ≤ s.toNat)
    (x : View) (p : Fin 16) (small : fd.toNat < 32) :
    file (frame s x) p fd = file x.ram p fd := by
  have addr := slot_nat p small
  apply (frame_frame area x).load
  exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩

theorem frame_flags {fd : Addr} (area : Inside Workspace s 40) (lo : 0x1220000 ≤ s.toNat)
    (x : View) (p : Fin 16) (small : fd.toNat < 32) :
    flags (frame s x) p fd = flags x.ram p fd := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  apply (frame_frame area x).load
  exact ⟨by omega,by omega,fun _ _ _ h => by unfold Window at h; omega⟩

theorem loads {y : View} {p : Fin 16} (pushed : Pushed s x y) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) (area : Inside Workspace s 40) (lo : 0x1220000 ≤ s.toNat) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 3 y (Loaded s x p) := by
  have narrow := small32 (Nat.le_of_lt small)
  have a7 : y.regs[7] = procAddr p := (pushed.keep 7 (by decide) (by decide)).trans arg
  have a6 : y.regs[6] = x.regs[6] := pushed.keep 6 (by decide) (by decide)
  have hf := frame_file area lo x p small
  have hg := frame_flags area lo x p small
  rw [← pushed.ram] at hf hg
  apply AvoidCert.atPc pushed.pc
  slot_avoid_step (mark _ _ ip202e41 rfl unchanged) with [a6,narrow]
  slot_avoid_step (mark _ _ ip202e43 rfl unchanged) with [Direct.FsRecovery.Form16.read16,
    Direct.FsRecovery.Form16.halfword,a7,a6,narrow]
  · exact (slot_word p small).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip202e4b rfl unchanged) with [Fcntl.read8X,a7,a6,narrow]
  · exact (flag_inside p small).mono fun _ => Workspace.input
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,pushed.ram⟩
  · simpa using pushed.sp
  · first | rfl | simp
  · rw [← hf]
    simp [file,slotAddr]
  · rw [← hg]
    simp [flags,Fcntl.flagAddr]
  · intro j hj ne
    simp at ne
    obtain ⟨a,b,c,d,f⟩ := ne
    simp [Ne.symm a,Ne.symm b,Ne.symm f]
    exact pushed.keep j hj (by simp; omega)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
