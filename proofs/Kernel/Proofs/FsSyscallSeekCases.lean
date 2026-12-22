import Kernel.Proofs.FsSyscallSeekTail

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

theorem arith_le (k : Fin 128) (n : Nat) (b d : Addr) : n ≤ (arithmetic k n b d).steps := by
  unfold arithmetic
  split
  · exact Nat.le_add_right _ _
  · split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

theorem arithFrom {A : List Nat} (h : y.pc = 0x202bcd) (keep : KeepsRegs A x.regs y.regs)
    (sub : ∀ j, j ∉ [0,1,4,5,6,7,8] → j ∉ A) (no4 : 4 ∉ A) (no6 : 6 ∉ A) (no2 : 2 ∉ A)
    (ram : y.ram = x.ram) (sp : x.regs[4] = 0x123ff10) (ptr : x.regs[6] = ofileAddr k.val)
    (top : memLoad x.ram 0x123ff18 64 = 0x200cae) (ax : y.regs[0] = SysSeek.invalid)
    (n : Nat) (base : Addr) (cx : y.regs[1] = base) :
    Cert ((arithmetic k n base x.regs[2]).steps - n) y (Tail x (arithmetic k n base x.regs[2])) := by
  have t := arithTail (k := k) h (by rw [keep 4 (by decide) no4]; exact sp)
    (by rw [keep 6 (by decide) no6]; exact ptr) (by rw [ram]; exact top) ax n
  rw [cx,keep 2 (by decide) no2] at t
  refine t.weaken fun z hz => ⟨hz.pc,hz.sp,hz.ax,by rw [hz.bp,ram],?_,?_⟩
  · exact keeps_join keep hz.keep sub fun _ f => f
  · rw [hz.ram,ram]

theorem regularTail (pc : x.pc = 0x202b97) (sp : x.regs[4] = 0x123ff10)
    (ptr : x.regs[6] = ofileAddr k.val) (top : memLoad x.ram 0x123ff18 64 = 0x200cae)
    (bound : (ofObj x.ram k.val).toNat < 256) :
    Cert ((regular x.ram k x.regs[2] x.regs[1]).steps - 19) x
      (Tail x (regular x.ram k x.regs[2] x.regs[1])) := by
  unfold regular
  by_cases w0 : x.regs[1] = 0
  · rw [ite_eq_left w0]
    have le := arith_le k 22 0 x.regs[2]
    rw [show (arithmetic k 22 0 x.regs[2]).steps - 19 =
      3 + ((arithmetic k 22 0 x.regs[2]).steps - 22) by omega]
    refine AvoidCert.bind (whenceSet pc) fun y h => ?_
    obtain ⟨yp,yax,ykeep,yram⟩ := h
    rw [ite_eq_left w0] at yp
    exact arithFrom yp ykeep (fun j f => by simp at f ⊢; omega) (by decide) (by decide)
      (by decide) yram sp ptr top yax 22 0 ((ykeep 1 (by decide) (by decide)).trans w0)
  rw [ite_eq_right w0]
  by_cases w2 : x.regs[1] = 2
  · rw [ite_eq_left w2]
    have le := arith_le k 28 (sizeNow x.ram k) x.regs[2]
    rw [show (arithmetic k 28 (sizeNow x.ram k) x.regs[2]).steps - 19 =
      3 + (2 + (4 + ((arithmetic k 28 (sizeNow x.ram k) x.regs[2]).steps - 28))) by omega]
    refine AvoidCert.bind (whenceSet pc) fun y h => ?_
    obtain ⟨yp,yax,ykeep,yram⟩ := h
    rw [ite_eq_right w0] at yp
    refine AvoidCert.bind (whenceEnd yp) fun u g => ?_
    obtain ⟨up,uregs,uram⟩ := g
    rw [(ykeep 1 (by decide) (by decide)),ite_eq_left w2] at up
    have uptr : u.regs[6] = ofileAddr k.val := by
      rw [uregs,ykeep 6 (by decide) (by decide)]; exact ptr
    refine AvoidCert.bind (loadEnd up uptr (by rw [uram,yram]; exact bound)) fun v f => ?_
    obtain ⟨vp,vcx,vkeep,vram⟩ := f
    have keep : KeepsRegs [0,1] x.regs v.regs := fun j hj free => by
      rw [vkeep j hj (by simp at free ⊢; omega),uregs,ykeep j hj (by simp at free ⊢; omega)]
    exact arithFrom vp keep (fun j f => by simp at f ⊢; omega) (by decide) (by decide)
      (by decide) (by rw [vram,uram,yram]) sp ptr top
      (by rw [vkeep 0 (by decide) (by decide),uregs]; exact yax) 28 _
      (by rw [vcx,uram,yram])
  rw [ite_eq_right w2]
  by_cases w1 : x.regs[1] = 1
  · rw [ite_eq_left w1]
    have le := arith_le k 29 (position x.ram k) x.regs[2]
    rw [show (arithmetic k 29 (position x.ram k) x.regs[2]).steps - 19 =
      3 + (2 + (2 + (3 + ((arithmetic k 29 (position x.ram k) x.regs[2]).steps - 29)))) by omega]
    refine AvoidCert.bind (whenceSet pc) fun y h => ?_
    obtain ⟨yp,yax,ykeep,yram⟩ := h
    rw [ite_eq_right w0] at yp
    refine AvoidCert.bind (whenceEnd yp) fun u g => ?_
    obtain ⟨up,uregs,uram⟩ := g
    rw [(ykeep 1 (by decide) (by decide)),ite_eq_right w2] at up
    refine AvoidCert.bind (whenceCur up) fun u' g' => ?_
    obtain ⟨up',uregs',uram'⟩ := g'
    rw [uregs,(ykeep 1 (by decide) (by decide)),ite_eq_left w1] at up'
    have uptr : u'.regs[6] = ofileAddr k.val := by
      rw [uregs',uregs,ykeep 6 (by decide) (by decide)]; exact ptr
    refine AvoidCert.bind (loadCur up' uptr) fun v f => ?_
    obtain ⟨vp,vcx,vkeep,vram⟩ := f
    have keep : KeepsRegs [0,1] x.regs v.regs := fun j hj free => by
      rw [vkeep j hj (by simp at free ⊢; omega),uregs',uregs,
        ykeep j hj (by simp at free ⊢; omega)]
    exact arithFrom vp keep (fun j f => by simp at f ⊢; omega) (by decide) (by decide)
      (by decide) (by rw [vram,uram',uram,yram]) sp ptr top
      (by rw [vkeep 0 (by decide) (by decide),uregs',uregs]; exact yax) 29 _
      (by rw [vcx,uram',uram,yram])
  rw [ite_eq_right w1]
  show Cert (3 + (2 + (2 + 2))) x _
  refine AvoidCert.bind (whenceSet pc) fun y h => ?_
  obtain ⟨yp,yax,ykeep,yram⟩ := h
  rw [ite_eq_right w0] at yp
  refine AvoidCert.bind (whenceEnd yp) fun u g => ?_
  obtain ⟨up,uregs,uram⟩ := g
  rw [(ykeep 1 (by decide) (by decide)),ite_eq_right w2] at up
  refine AvoidCert.bind (whenceCur up) fun u' g' => ?_
  obtain ⟨up',uregs',uram'⟩ := g'
  rw [uregs,(ykeep 1 (by decide) (by decide)),ite_eq_right w1] at up'
  refine (restore up' (by rw [uregs',uregs,ykeep 4 (by decide) (by decide)]; exact sp)
    (by rw [uram',uram,yram]; exact top) SysSeek.invalid
    (by rw [uregs',uregs]; exact yax)).weaken fun z hz => ?_
  refine hz.back (A := [0]) (fun j hj free => by rw [uregs',uregs]; exact ykeep j hj free)
    (fun j f => by simp at f ⊢; omega) (by rw [uram',uram,yram]) rfl (by rw [uram',uram,yram]; rfl)

end Kernel.Proofs.Direct.SlotModel.SysSeek.Body
