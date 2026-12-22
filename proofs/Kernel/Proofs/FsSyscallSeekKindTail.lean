import Kernel.Proofs.FsSyscallSeekCases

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

theorem regular_ge (m : Ram) (k : Fin 128) (d w : Addr) : 19 ≤ (regular m k d w).steps := by
  unfold regular
  split
  · exact Nat.le_trans (by decide) (arith_le k 22 0 d)
  · split
    · exact Nat.le_trans (by decide) (arith_le k 28 _ d)
    · split
      · exact Nat.le_trans (by decide) (arith_le k 29 _ d)
      · decide

theorem classify_ge (m : Ram) (k : Fin 128) (d w : Addr) : 19 ≤ (classify m k d w).steps := by
  unfold classify
  split
  · exact regular_ge m k d w
  · split
    · split <;> simp
    · simp

theorem otherTail (pc : x.pc = 0x202b7d) (sp : x.regs[4] = 0x123ff10)
    (ptr : x.regs[6] = ofileAddr k.val) (top : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (di : x.regs[7].setWidth 32 = ofKind x.ram k.val) (file : ofKind x.ram k.val ≠ 1) :
    Cert ((classify x.ram k x.regs[2] x.regs[1]).steps - 19) x
      (Tail x (classify x.ram k x.regs[2] x.regs[1])) := by
  unfold classify
  rw [ite_eq_right file]
  by_cases dir : ofKind x.ram k.val = 2
  · rw [ite_eq_left dir]
    by_cases zr : x.regs[1] ||| x.regs[2] = 0
    · rw [ite_eq_left zr]
      show Cert (3 + (3 + (2 + 4))) x _
      refine AvoidCert.bind (other pc) fun y h => ?_
      obtain ⟨yp,yax,ykeep,yram⟩ := h
      rw [di,ite_eq_left dir] at yp
      refine AvoidCert.bind (directory yp) fun u g => ?_
      obtain ⟨up,uax,ukeep,uram⟩ := g
      rw [ykeep 1 (by decide) (by decide),ykeep 2 (by decide) (by decide),ite_eq_left zr] at up
      refine AvoidCert.bind (zero up) fun v f => ?_
      obtain ⟨vp,vcx,vkeep,vram⟩ := f
      have keep : KeepsRegs [0,1] x.regs v.regs := fun j hj free => by
        rw [vkeep j hj (by simp at free ⊢; omega),ukeep j hj (by simp at free ⊢; omega),
          ykeep j hj (by simp at free ⊢; omega)]
      refine (storeRet (k := k) vp (by rw [keep 4 (by decide) (by decide)]; exact sp)
        (by rw [keep 6 (by decide) (by decide)]; exact ptr)
        (by rw [vram,uram,yram]; exact top)).weaken fun z hz => ?_
      obtain ⟨zp,zsp,zax,zbp,zkeep,zram⟩ := hz
      refine ⟨zp,zsp,zax.trans vcx,by rw [zbp,vram,uram,yram],?_,?_⟩
      · intro j hj free
        rw [zkeep j hj (by simp at free ⊢; omega),keep j hj (by simp at free ⊢; omega)]
      · rw [zram,vcx,vram,uram,yram]
        rfl
    · rw [ite_eq_right zr]
      show Cert (3 + (3 + 2)) x _
      refine AvoidCert.bind (other pc) fun y h => ?_
      obtain ⟨yp,yax,ykeep,yram⟩ := h
      rw [di,ite_eq_left dir] at yp
      refine AvoidCert.bind (directory yp) fun u g => ?_
      obtain ⟨up,uax,ukeep,uram⟩ := g
      rw [ykeep 1 (by decide) (by decide),ykeep 2 (by decide) (by decide),ite_eq_right zr] at up
      have keep : KeepsRegs [0,1] x.regs u.regs := fun j hj free => by
        rw [ukeep j hj (by simp at free ⊢; omega),ykeep j hj (by simp at free ⊢; omega)]
      refine (restore up (by rw [keep 4 (by decide) (by decide)]; exact sp)
        (by rw [uram,yram]; exact top) SysSeek.invalid uax).weaken fun z hz => ?_
      exact hz.back keep (fun j f => by simp at f ⊢; omega) (by rw [uram,yram]) rfl
        (by rw [uram,yram]; rfl)
  · rw [ite_eq_right dir]
    show Cert (3 + 2) x _
    refine AvoidCert.bind (other pc) fun y h => ?_
    obtain ⟨yp,yax,ykeep,yram⟩ := h
    rw [di,ite_eq_right dir] at yp
    refine (restore yp (by rw [ykeep 4 (by decide) (by decide)]; exact sp)
      (by rw [yram]; exact top) SysSeek.unseekable yax).weaken fun z hz => ?_
    exact hz.back ykeep (fun j f => by simp at f ⊢; omega) yram rfl (by rw [yram]; rfl)

theorem kindTail (pc : x.pc = 0x202b75) (sp : x.regs[4] = 0x123ff10)
    (ptr : x.regs[6] = ofileAddr k.val) (top : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (bound : ofKind x.ram k.val = 1 → (ofObj x.ram k.val).toNat < 256) :
    Cert ((classify x.ram k x.regs[2] x.regs[1]).steps - 16) x
      (Tail x (classify x.ram k x.regs[2] x.regs[1])) := by
  have ge := classify_ge x.ram k x.regs[2] x.regs[1]
  rw [show (classify x.ram k x.regs[2] x.regs[1]).steps - 16 =
    3 + ((classify x.ram k x.regs[2] x.regs[1]).steps - 19) by omega]
  refine AvoidCert.bind (loadKind pc ptr) fun y h => ?_
  obtain ⟨yp,ydi,ykeep,yram⟩ := h
  have k1 : y.regs[1] = x.regs[1] := ykeep 1 (by decide) (by decide)
  have k2 : y.regs[2] = x.regs[2] := ykeep 2 (by decide) (by decide)
  have ysp : y.regs[4] = 0x123ff10 := by rw [ykeep 4 (by decide) (by decide)]; exact sp
  have yptr : y.regs[6] = ofileAddr k.val := by rw [ykeep 6 (by decide) (by decide)]; exact ptr
  have ytop : memLoad y.ram 0x123ff18 64 = 0x200cae := by rw [yram]; exact top
  by_cases file : ofKind x.ram k.val = 1
  · have eq : classify x.ram k x.regs[2] x.regs[1] = regular x.ram k x.regs[2] x.regs[1] := by
      unfold classify
      rw [ite_eq_left file]
    rw [ite_eq_left file] at yp
    have t := regularTail (k := k) yp ysp yptr ytop (by rw [yram]; exact bound file)
    rw [yram,k1,k2] at t
    rw [eq]
    exact t.weaken fun z hz => hz.back ykeep (fun j f => by simp at f ⊢; omega) yram rfl
      (by rw [yram])
  · rw [ite_eq_right file] at yp
    have t := otherTail (k := k) yp ysp yptr ytop (by rw [ydi,yram]) (by rw [yram]; exact file)
    rw [yram,k1,k2] at t
    exact t.weaken fun z hz => hz.back ykeep (fun j f => by simp at f ⊢; omega) yram rfl
      (by rw [yram])

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body
