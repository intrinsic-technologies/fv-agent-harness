import Kernel.Proofs.FsSyscallSeekArith
import Kernel.Proofs.PrepMapSeekReturn

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Body
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open DwordCompare.Write (position setPosition sizeNow)
open SysSeek (Decision arithmetic regular classify)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {k : Fin 128}

structure Tail (x : View) (q : Decision) (z : View) : Prop where
  pc : z.pc = 0x200cae
  sp : z.regs[4] = 0x123ff20
  ax : z.regs[0] = q.result
  bp : z.regs[5] = memLoad x.ram 0x123ff10 64
  keep : KeepsRegs [0,1,4,5,6,7,8] x.regs z.regs
  ram : z.ram = q.update x.ram

theorem keeps_join {A B : List Nat} {r s t : Direct.Regs} (h : KeepsRegs A r s)
    (g : KeepsRegs B s t) (hA : ∀ j, j ∉ [0,1,4,5,6,7,8] → j ∉ A)
    (hB : ∀ j, j ∉ [0,1,4,5,6,7,8] → j ∉ B) :
    KeepsRegs [0,1,4,5,6,7,8] r t := fun j hj free =>
  (g j hj (hB j free)).trans (h j hj (hA j free))

theorem restore (pc : x.pc = 0x202b95) (sp : x.regs[4] = 0x123ff10)
    (top : memLoad x.ram 0x123ff18 64 = 0x200cae) (r : Addr) (ax : x.regs[0] = r) :
    Cert 2 x (Tail x ⟨0,r,none⟩) :=
  (popRet pc sp top).weaken fun _ h =>
    ⟨h.1,h.2.1,(h.2.2.2.1 0 (by decide) (by decide)).trans ax,h.2.2.1,
      fun j hj free => h.2.2.2.1 j hj (by simp at free ⊢; omega),h.2.2.2.2⟩

theorem Tail.back {A : List Nat} {q r : Decision} (h : Tail y r z) (keep : KeepsRegs A x.regs y.regs)
    (sub : ∀ j, j ∉ [0,1,4,5,6,7,8] → j ∉ A) (ram : y.ram = x.ram)
    (res : r.result = q.result) (up : r.update y.ram = q.update x.ram) : Tail x q z :=
  ⟨h.pc,h.sp,h.ax.trans res,by rw [h.bp,ram],keeps_join keep h.keep sub fun _ f => f,
    h.ram.trans up⟩

theorem arithTail (pc : x.pc = 0x202bcd) (sp : x.regs[4] = 0x123ff10)
    (ptr : x.regs[6] = ofileAddr k.val) (top : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (ax : x.regs[0] = SysSeek.invalid) (n : Nat) :
    Cert ((arithmetic k n x.regs[1] x.regs[2]).steps - n) x
      (Tail x (arithmetic k n x.regs[1] x.regs[2])) := by
  unfold arithmetic
  by_cases ov : SysSeek.overflow x.regs[1] x.regs[2]
  · rw [ite_eq_left ov]
    show Cert (n+10-n) x _
    rw [show n+10-n = 8+2 by omega]
    refine AvoidCert.bind (overflowTest pc) fun y h => ?_
    obtain ⟨yp,keep,ram⟩ := h
    rw [ite_eq_left ov] at yp
    refine (restore yp (by rw [keep 4 (by decide) (by decide)]; exact sp) (by rw [ram]; exact top)
      SysSeek.invalid (by rw [keep 0 (by decide) (by decide)]; exact ax)).weaken fun z hz =>
      hz.back keep (fun j f => by simp at f ⊢; omega) ram rfl (by rw [ram]; rfl)
  rw [ite_eq_right ov]
  by_cases neg : (x.regs[1] + x.regs[2]).toInt < 0
  · rw [ite_eq_left neg]
    show Cert (n+12-n) x _
    rw [show n+12-n = 8+(2+2) by omega]
    refine AvoidCert.bind (overflowTest pc) fun y h => ?_
    obtain ⟨yp,keep,ram⟩ := h
    rw [ite_eq_right ov] at yp
    have k1 : y.regs[1] = x.regs[1] := keep 1 (by decide) (by decide)
    have k2 : y.regs[2] = x.regs[2] := keep 2 (by decide) (by decide)
    refine AvoidCert.bind (addSign yp) fun u g => ?_
    obtain ⟨up,ucx,ukeep,uram⟩ := g
    rw [k1,k2,ite_eq_left neg] at up
    have uk : KeepsRegs [1,7,8] x.regs u.regs := keeps_join' keep ukeep
    refine (restore up (by rw [ukeep 4 (by decide) (by decide),keep 4 (by decide) (by decide)]; exact sp)
      (by rw [uram,ram]; exact top) SysSeek.invalid
      (by rw [ukeep 0 (by decide) (by decide),keep 0 (by decide) (by decide)]; exact ax)).weaken
      fun z hz => hz.back uk (fun j f => by simp at f ⊢; omega) (uram.trans ram) rfl
        (by rw [uram,ram]; rfl)
  · rw [ite_eq_right neg]
    show Cert (n+14-n) x _
    rw [show n+14-n = 8+(2+4) by omega]
    refine AvoidCert.bind (overflowTest pc) fun y h => ?_
    obtain ⟨yp,keep,ram⟩ := h
    rw [ite_eq_right ov] at yp
    have k1 : y.regs[1] = x.regs[1] := keep 1 (by decide) (by decide)
    have k2 : y.regs[2] = x.regs[2] := keep 2 (by decide) (by decide)
    refine AvoidCert.bind (addSign yp) fun u g => ?_
    obtain ⟨up,ucx,ukeep,uram⟩ := g
    rw [k1,k2,ite_eq_right neg] at up
    rw [k1,k2] at ucx
    refine (storeRet (k := k) up
      (by rw [ukeep 4 (by decide) (by decide),keep 4 (by decide) (by decide)]; exact sp)
      (by rw [ukeep 6 (by decide) (by decide),keep 6 (by decide) (by decide)]; exact ptr)
      (by rw [uram,ram]; exact top)).weaken fun z hz => ?_
    obtain ⟨zp,zsp,zax,zbp,zkeep,zram⟩ := hz
    refine ⟨zp,zsp,zax.trans ucx,?_,?_,?_⟩
    · rw [zbp,uram,ram]
    · intro j hj free
      rw [zkeep j hj (by simp at free ⊢; omega),ukeep j hj (by simp at free ⊢; omega),
        keep j hj (by simp at free ⊢; omega)]
    · rw [zram,ucx,uram,ram]
      rfl
where
  keeps_join' {r s t : Direct.Regs} (h : KeepsRegs [7,8] r s) (g : KeepsRegs [1] s t) :
      KeepsRegs [1,7,8] r t := fun j hj free =>
    (g j hj (by simp at free ⊢; omega)).trans (h j hj (by simp at free ⊢; omega))

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body
