import Kernel.Proofs.ProcRecoverySrcArgs
import Kernel.Proofs.ProcRecoveryBytes
import Kernel.Proofs.HighCopyLoop
import Kernel.Proofs.HighCert
import Kernel.Proofs.RoleLoaderImage

namespace Kernel.Proofs.Direct.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Input (s a : Addr) (n : Nat) : Prop where
  area : Inside HighCert.Modules a n
  below : a.toNat + n ≤ s.toNat - 16
  separate : Separate elfPhdrsAddr n a n

def outside (s : Addr) (n : Nat) (p : Addr) : Prop :=
  ¬ Window elfPhdrsAddr.toNat n p ∧ ¬ Window (s.toNat - 16) 40 p

structure Copied (s a : Addr) (n : Nat) (x z : View) : Prop where
  pc : z.pc = 0x20602d
  sp : z.regs[4] = s + 32
  ax : z.regs[0] = 0
  regs : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs z.regs
  bytes : PrepCopy.Copied x.ram z.ram elfPhdrsAddr a n
  frame : Frame (outside s n) x.ram z.ram

variable {s src off a : Addr} {n : Nat} {x y z : View}

theorem Caller.copyArea (h : Caller s src off n x) :
    Inside Workspace (s - 16) 16 ∧ Separate (s - 16) 16 elfPhdrsAddr n ∧
    Inside Workspace elfPhdrsAddr n := by
  have eq : (s - 16).toNat = s.toNat - 16 := h.below 16 (by decide)
  have dst : elfPhdrsAddr.toNat = 0x6295c0 := rfl
  have := h.low
  have := h.high
  have := h.limit
  refine ⟨⟨by omega,by omega,fun _ lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩,?_,?_⟩
  · unfold Separate
    omega
  · exact ⟨by omega,by omega,fun _ lo hi => .inl ⟨by omega,by omega⟩⟩

theorem Input.boot {w : Kernel.Spec.World.InitialWorld} {r : RoleLoader.Role}
    (h : Caller s src off n x) (im : RoleLoader.Image w r x.ram)
    (fit : off.toNat + n ≤ (r.bytes w).size) :
    Input s (r.source + off) n := by
  obtain ⟨_,_,lo,hi⟩ := r.bounds
  have := im.elf.2.1
  have := h.low
  have dst : elfPhdrsAddr.toNat = 0x6295c0 := rfl
  have e : (r.source + off).toNat = r.source.toNat + off.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  refine ⟨⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩,by omega,?_⟩
  unfold Separate
  omega

theorem Copy.read {b : ByteArray} {base : Nat} (c : Copy s a n x y)
    (h : Caller s src off n x) (i : Input s a n) (srcBytes : FileBytes x.ram a b base n) :
    HighCert.Read y.ram a a n := by
  have := i.below
  have := h.low
  have := h.high
  refine ⟨.inr ⟨rfl,i.area.mono fun _ m => .inr (.inr (.inr m))⟩,?_⟩
  intro k hk
  have e : (a + bump k).toNat = a.toNat + k := addr_sum a k (by omega)
  rw [c.mem,h.calledFrame _ (a+bump k) (by unfold Window; omega),
    h.savedFrame (a+bump k) (by unfold spill Window; omega)]
  unfold bump
  rw [show peek x.ram (a + BitVec.ofNat 64 k) = some (Kernel.Spec.Elf.baByte b (base+k)) from
    srcBytes k hk]
  rfl

theorem Copy.store (c : Copy s a n x y) (h : Caller s src off n x)
    (present : ∀ p, Window elfPhdrsAddr.toNat n p → (peek x.ram p).isSome) :
    HighCert.Store y.ram elfPhdrsAddr elfPhdrsAddr n := by
  have dst : elfPhdrsAddr.toNat = 0x6295c0 := rfl
  have := h.limit
  have := h.low
  refine ⟨.inr ⟨rfl,h.copyArea.2.2.mono fun _ => .inl⟩,?_⟩
  intro k hk
  have e : (elfPhdrsAddr + bump k).toNat = elfPhdrsAddr.toNat + k :=
    addr_sum _ _ (by omega)
  rw [c.mem,h.calledFrame _ (elfPhdrsAddr+bump k) (by unfold Window; omega),
    h.savedFrame (elfPhdrsAddr+bump k) (by unfold spill Window; omega)]
  exact present _ (by unfold Window; omega)

theorem Input.spill (i : Input s a n) (h : Caller s src off n x) :
    Separate (s-16) 8 a n := by
  have eq : (s-16).toNat = s.toNat-16 := h.below 16 (by decide)
  have := i.below
  have := h.high
  unfold Separate
  omega

abbrev AfterCopy (s a : Addr) (n : Nat) (y z : View) :=
  HighCopy.Post (s-16) 0x206237 elfPhdrsAddr elfPhdrsAddr a n y z

theorem preserveWords (h : Caller s src off n x) (c : Copy s a n x y)
    (u : AfterCopy s a n y z) : Words s x z.ram := by
  have eq : (s - 16).toNat = s.toNat - 16 := h.below 16 (by decide)
  have dst : elfPhdrsAddr.toNat = 0x6295c0 := rfl
  have := h.low
  have := h.limit
  apply h.wordsAfter (y := z)
  refine Frame.trans (m' := y.ram) ?_ ?_
  · rw [c.mem]
    apply (h.calledFrame _).mono
    intro p hp
    unfold saved Window at hp
    unfold Window
    omega
  · apply u.frame.mono
    intro p hp
    unfold saved Window at hp
    unfold HighCopy.outside Window
    omega

theorem preserveFrame (h : Caller s src off n x) (c : Copy s a n x y)
    (u : AfterCopy s a n y z) : Frame (outside s n) x.ram z.ram := by
  have eq : (s - 16).toNat = s.toNat - 16 := h.below 16 (by decide)
  have := h.low
  refine Frame.trans ?_ (u.frame.mono ?_)
  · rw [c.mem]
    refine Frame.trans (h.savedFrame.mono ?_) ((h.calledFrame _).mono ?_)
    · intro p hp
      unfold outside Window at hp
      unfold spill Window
      omega
    · intro p hp
      unfold outside Window at hp
      unfold Window
      omega
  · intro p hp
    unfold outside Window at hp
    unfold HighCopy.outside Window
    omega

theorem copyBytes (h : Caller s src off n x) (c : Copy s a n x y)
    (i : Input s a n) (u : AfterCopy s a n y z) :
    PrepCopy.Copied x.ram z.ram elfPhdrsAddr a n := by
  intro k hk
  have := h.low
  have := i.below
  have e : (a + bump k).toNat = a.toNat + k := addr_sum a k (by have := h.high; omega)
  have f : peek y.ram (a + bump k) = peek x.ram (a + bump k) := by
    rw [c.mem,h.calledFrame _ (a+bump k) (by unfold Window; omega),
      h.savedFrame (a+bump k) (by unfold spill Window; omega)]
  rw [u.copied k hk,f]

theorem Copied.file {b : ByteArray} {base : Nat} (r : Copied s a n x z)
    (src : FileBytes x.ram a b base n) : FileBytes z.ram elfPhdrsAddr b base n := by
  apply src.copy
  intro k hk
  have v := r.bytes k hk
  unfold bump at v
  rw [show peek x.ram (a + BitVec.ofNat 64 k) = some (Kernel.Spec.Elf.baByte b (base+k)) from
    src k hk] at v ⊢
  exact v

theorem finishCopy (h : Caller s src off n x) (c : Copy s a n x y)
    (i : Input s a n) (u : AfterCopy s a n y z) :
    Cert 5 z (Copied s a n x) := by
  have w := preserveWords h c u
  have sp : z.regs[4] = s := u.sp.trans (BitVec.sub_add_cancel _ _)
  have regs : KeepsRegs scratch x.regs z.regs :=
    c.regs.trans (u.regs.mono (by intro j hj; simp at hj; simp [scratch]; grind))
  apply Cert.atPc u.pc
  direct_step ip206237
  refine Cert.weaken (leave h ?_ ?_ ?_ ?_) ?_
  · rfl
  · simpa using sp
  · apply regs.trans
    intro j hj keep
    have na : 0 ≠ j := fun e => keep (by simp [scratch,e])
    simp [na]
  · exact w
  · intro t r
    refine ⟨r.pc,r.sp,?_,r.regs,?_,?_⟩
    · rw [r.ax]; simp [Form.xor_self]
    · rw [r.mem]; exact copyBytes (z := z) h c i u
    · rw [r.mem]; exact preserveFrame (z := z) h c u

end Kernel.Proofs.Direct.ProcRecovery.Source
