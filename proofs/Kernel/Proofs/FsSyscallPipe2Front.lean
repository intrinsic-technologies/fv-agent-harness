import Kernel.Proofs.FsSyscallPipe2Setup
import Kernel.Proofs.FsSyscallPipe2CopyAt

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {i : Fin 16} {x y : View}

structure Front (x y : View) : Prop where
  pc : y.pc = 0x202cf5
  sp : y.regs[4] = 0x123fed0
  array : y.regs[3] = x.regs[6]
  proc : y.regs[14] = x.regs[7]
  arg : y.regs[7] = x.regs[7]
  flags : y.regs[15] = x.regs[2]
  len : y.regs[2] = 8
  mode : y.regs[1] = 1
  bp : y.regs[5] = 0x123ff10
  saves : ∃ u : View, KeepsRegs [0] x.regs u.regs ∧ u.ram = x.ram ∧
    y.ram = Direct.UserCopy.saved 0x123fee8 u ∧ Direct.UserCopy.Words 0x123fee8 0x200cae u y.ram

theorem saved_area : Inside Direct.Workspace 0x123fee8 56 := by
  refine ⟨by decide,by decide,fun p lo hi => ?_⟩
  unfold Direct.Workspace
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem frontA (pc : x.pc = 0x202cc0) (sp : x.regs[4] = 0x123ff18)
    (top : memLoad x.ram 0x123ff18 64 = 0x200cae) (good : flagsOk x) :
    ACert (3 + (7 + 6)) x (Front x) := by
  refine (flagsGood pc good).bind fun y1 ⟨p1,_,keep1,ram1⟩ => ?_
  have sp1 : y1.regs[4] = 0x123ff18 := (keep1 4 (by decide) (by decide)).trans sp
  refine (save p1 sp1).bind fun y2 h2 => ?_
  have p2 : y2.pc = 0x202cde := h2.pc.trans (by decide)
  refine (setup p2 h2.sp).weaken fun y3 h3 => ?_
  have k1 (t : Nat) (ht : t < 32) (ne : t ≠ 0) : y1.regs[t] = x.regs[t] :=
    keep1 t ht (by simp [ne])
  have k2 (t : Nat) (ht : t < 32) (n4 : t ≠ 4) (n5 : t ≠ 5) : y2.regs[t] = y1.regs[t] :=
    h2.regs t ht (by simp [n4,n5])
  have top1 : memLoad y1.ram (0x123fee8 + 48) 64 = 0x200cae := by
    rw [ram1]
    exact top
  refine ⟨h3.pc,h3.sp,?_,?_,?_,?_,h3.len,h3.mode,?_,y1,keep1,ram1,?_,?_⟩
  · rw [h3.array,k2 6 (by decide) (by decide) (by decide),k1 6 (by decide) (by decide)]
  · rw [h3.proc,k2 7 (by decide) (by decide) (by decide),k1 7 (by decide) (by decide)]
  · rw [h3.keep 7 (by decide) (by decide),k2 7 (by decide) (by decide) (by decide),
      k1 7 (by decide) (by decide)]
  · rw [h3.flags,k2 2 (by decide) (by decide) (by decide),k1 2 (by decide) (by decide)]
  · exact (h3.keep 5 (by decide) (by decide)).trans (h2.bp.trans (by decide))
  · rw [h3.ram,h2.mem]
  · rw [h3.ram,h2.mem]
    exact Direct.UserCopy.saved_words saved_area top1

theorem accessFailK (h : AtAccess i x) {u : View}
    (words : Direct.UserCopy.Words 0x123fee8 0x200cae u x.ram) (bad : access i x.ram x ≠ 0) :
    ∃ n, SCert n x (fun z => ∃ t v, Tested i x.ram x t ∧ KeepsRegs [4] t.regs v.regs ∧
      v.ram = t.ram ∧ Direct.UserCopy.Returned 0x123fee8 0x200cae u v z) := by
  obtain ⟨n,cert⟩ := accessK h (Frame.refl x.ram)
  refine ⟨n + 8,cert.bind fun t ht => ?_⟩
  have pc : t.pc = 0x202d09 := by rw [ht.pc,ite_eq_right bad]
  have wt := words_frame words ht.frame fun p lo hi w => by unfold Window at w; omega
  exact (epilogueK pc ht.sp wt).weaken fun z ⟨v,keep,ram,ret⟩ => ⟨t,v,ht,keep,ram,ret⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
