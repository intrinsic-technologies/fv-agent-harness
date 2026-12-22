import Kernel.Proofs.FsSyscallSeekKindTail
import Kernel.Proofs.PrepMapSeekReturn

namespace Kernel.Proofs.Direct.SlotModel.SysSeek.Body
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (FdTables slotNumber)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.FsRun (Balanced Records)
open DwordCompare.Write (slotWord slotValue ebadf activeFile)
open SysSeek (Decision choose resolve classify Returned ReadByte)
open SysRead.Secure (dispatchBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

local notation "lm" => KernelLinkMap.pinned

variable {x y z : View} {i : Fin 16} {k : Fin 128}

theorem pushFrame (m : Ram) (v : Addr) : Frame dispatchBytes m (memStore m 0x123ff10 v) :=
  Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem pushRead (m : Ram) (v : Addr) : Frame ReadByte m (memStore m 0x123ff10 v) := by
  refine Frame.afterWrite _ _ _ (.refl _) (by decide) fun p hp lo hi => ?_
  have r : Records p := by
    rcases hp with t | f
    · exact t.records
    · exact ⟨by omega,by omega⟩
  unfold Records at r
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem returnedBad {u : View} (keep : KeepsRegs [0,4,6,7] y.regs u.regs)
    (pc : u.pc = 0x200cae) (sp : u.regs[4] = 0x123ff20) (ax : u.regs[0] = ebadf)
    (ram : u.ram = y.ram) (q : Decision) (res : q.result = ebadf) (none : q.write = Option.none) :
    Returned y q u := by
  refine ⟨pc,sp,ax.trans res.symm,fun j hj free => keep j hj (by simp at free ⊢; omega),?_⟩
  rw [ram]
  unfold Decision.update
  rw [none]
  exact fun _ _ => rfl

theorem run (pc : y.pc = 0x202b30) (sp : y.regs[4] = 0x123ff18)
    (ptr : y.regs[7] = proc lm i) (top : memLoad y.ram 0x123ff18 64 = 0x200cae)
    (tables : FdTables y.ram) (bal : Balanced y.ram) :
    Cert (choose y.ram i y.regs[6] y.regs[2] y.regs[1]).steps y
      (Returned y (choose y.ram i y.regs[6] y.regs[2] y.regs[1])) := by
  unfold choose
  by_cases small : y.regs[6].toNat < 32
  · rw [dite_eq_left small]
    let d : Fin 32 := ⟨y.regs[6].toNat,small⟩
    unfold resolve
    by_cases ok : 0 < (slotWord y.ram i d).toNat ∧ (slotWord y.ram i d).toNat ≤ 128
    · rw [dite_eq_left ok]
      let kk : Fin 128 := ⟨(slotWord y.ram i d).toNat - 1,by omega⟩
      show Cert (classify y.ram kk y.regs[2] y.regs[1]).steps y
        (Returned y (classify y.ram kk y.regs[2] y.regs[1]))
      have slot : slotNumber y.ram i d = kk.val + 1 := by
        show slotNumber y.ram i d = (slotWord y.ram i d).toNat - 1 + 1
        rw [Nat.sub_add_cancel ok.1,slotValue]
      have ge := classify_ge y.ram kk y.regs[2] y.regs[1]
      rw [show (classify y.ram kk y.regs[2] y.regs[1]).steps =
        3 + (4 + (7 + (2 + ((classify y.ram kk y.regs[2] y.regs[1]).steps - 16)))) by omega]
      refine AvoidCert.bind (checkFd pc) fun y1 h1 => ?_
      obtain ⟨p1,_,k1,r1⟩ := h1
      rw [ite_eq_right (by omega : ¬ 31 < y.regs[6].toNat)] at p1
      refine AvoidCert.bind (readFd i d p1 (by rw [k1 7 (by decide) (by decide)]; exact ptr)
        (by rw [k1 6 (by decide) (by decide)]; simp [d])) fun y2 h2 => ?_
      obtain ⟨p2,s2,k2,r2⟩ := h2
      rw [r1,ite_eq_left ok] at p2
      rw [r1] at s2
      refine AvoidCert.bind (found p2 s2 ok) fun y3 h3 => ?_
      obtain ⟨p3,ptr3,k3,r3⟩ := h3
      have sp3 : y3.regs[4] = 0x123ff18 := by
        rw [k3 4 (by decide) (by decide),k2 4 (by decide) (by decide),
          k1 4 (by decide) (by decide)]
        exact sp
      refine AvoidCert.bind (push p3 sp3) fun y4 h4 => ?_
      obtain ⟨p4,sp4,_,k4,r4⟩ := h4
      have ptr4 : y4.regs[6] = ofileAddr kk.val := by
        rw [k4 6 (by decide) (by decide)]
        exact ptr3
      have top4 : memLoad y4.ram 0x123ff18 64 = 0x200cae := by
        rw [r4,r3,r2,r1]
        exact (read_past _ _ _ _ _ (by decide)).trans top
      have fr : Frame ReadByte y.ram y4.ram := by
        rw [r4,r3,r2,r1]
        exact pushRead _ _
      have keep14 (j : Nat) (hj : j < 32) (free : j ∉ [0,1,4,5,6,7,8]) :
          y4.regs[j] = y.regs[j] := by
        rw [k4 j hj (by simp at free ⊢; omega),k3 j hj (by simp at free ⊢; omega),
          k2 j hj (by simp at free ⊢; omega),k1 j hj (by simp at free ⊢; omega)]
      have c1 : y4.regs[1] = y.regs[1] := by
        rw [k4 1 (by decide) (by decide),k3 1 (by decide) (by decide),
          k2 1 (by decide) (by decide),k1 1 (by decide) (by decide)]
      have c2 : y4.regs[2] = y.regs[2] := keep14 2 (by decide) (by decide)
      have cl : classify y4.ram kk y4.regs[2] y4.regs[1] = classify y.ram kk y.regs[2] y.regs[1] := by
        rw [c1,c2]
        exact SysSeek.classifyRead fr tables bal slot
      have bound : ofKind y4.ram kk.val = 1 → (ofObj y4.ram kk.val).toNat < 256 := fun tag => by
        have tagEq : ofKind y4.ram kk.val = ofKind y.ram kk.val := SysSeek.rowRead fr kk 4 32 (by decide)
        have obj : ofObj y4.ram kk.val = ofObj y.ram kk.val := SysSeek.rowRead fr kk 8 32 (by decide)
        rw [obj]
        exact (activeFile tables bal slot (tagEq ▸ tag)).1
      have t := kindTail (k := kk) p4 sp4 ptr4 top4 bound
      rw [cl] at t
      refine t.weaken fun z hz => ?_
      obtain ⟨zp,zsp,zax,zbp,zkeep,zram⟩ := hz
      refine ⟨zp,zsp,zax,?_,?_⟩
      · intro j hj free
        by_cases j5 : j = 5
        · subst j5
          rw [zbp,r4,read_back _ _ _ (by decide) (by decide),k3 5 (by decide) (by decide),
            k2 5 (by decide) (by decide),k1 5 (by decide) (by decide)]
        · rw [zkeep j hj (by simp at free ⊢; omega)]
          exact keep14 j hj (by simp at free ⊢; omega)
      · rw [zram,r4,r3,r2,r1]
        exact Decision.transfer _ (pushFrame _ _)
    · rw [dite_eq_right ok]
      show Cert (3 + (4 + 4)) y _
      refine AvoidCert.bind (checkFd pc) fun y1 h1 => ?_
      obtain ⟨p1,a1,k1,r1⟩ := h1
      rw [ite_eq_right (by omega : ¬ 31 < y.regs[6].toNat)] at p1
      refine AvoidCert.bind (readFd i d p1 (by rw [k1 7 (by decide) (by decide)]; exact ptr)
        (by rw [k1 6 (by decide) (by decide)]; simp [d])) fun y2 h2 => ?_
      obtain ⟨p2,_,k2,r2⟩ := h2
      rw [r1,ite_eq_right ok] at p2
      refine (invalidRet p2
        (by rw [k2 4 (by decide) (by decide),k1 4 (by decide) (by decide)]; exact sp)
        (by rw [r2,r1]; exact top)).weaken fun z hz => ?_
      obtain ⟨zp,zsp,zkeep,zram⟩ := hz
      refine returnedBad (fun j hj free => ?_) zp zsp ?_ (by rw [zram,r2,r1]) _ rfl rfl
      · rw [zkeep j hj (by simp at free ⊢; omega),k2 j hj (by simp at free ⊢; omega),
          k1 j hj (by simp at free ⊢; omega)]
      · rw [zkeep 0 (by decide) (by decide),k2 0 (by decide) (by decide)]
        exact a1
  · rw [dite_eq_right small]
    show Cert (3 + 4) y _
    refine AvoidCert.bind (checkFd pc) fun y1 h1 => ?_
    obtain ⟨p1,a1,k1,r1⟩ := h1
    rw [ite_eq_left (by omega : 31 < y.regs[6].toNat)] at p1
    refine (invalidRet p1 (by rw [k1 4 (by decide) (by decide)]; exact sp)
      (by rw [r1]; exact top)).weaken fun z hz => ?_
    obtain ⟨zp,zsp,zkeep,zram⟩ := hz
    refine returnedBad (fun j hj free => ?_) zp zsp ?_ (by rw [zram,r1]) _ rfl rfl
    · rw [zkeep j hj (by simp at free ⊢; omega),k1 j hj (by simp at free ⊢; omega)]
    · rw [zkeep 0 (by decide) (by decide)]
      exact a1

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body
