import Kernel.Proofs.FsRecoveryPutRefs

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {s : Addr} {n : Nat} {x : View}

def Room (s : Addr) (n : Nat) := 0x1220000 + n ≤ s.toNat ∧ s.toNat+8 ≤ 0x123fff8

theorem Room.inode (h : Room s n) (enough : 8 ≤ n) : Direct.FsRecovery.Inode.Stack s := by
  unfold Room at h
  unfold Direct.FsRecovery.Inode.Stack
  omega

theorem Room.next (h : Room s (n+8)) : Room (s-8) n := by
  have prev := (h.inode (by omega)).prev
  unfold Room at h ⊢
  omega

theorem Room.save (st : Room s n) (enough : 8 ≤ n) : Inside Workspace (s-8) 8 :=
  Inode.Stack.saved (st.inode enough)

theorem Room.read (st : Room s n) : Inside Inputs s 8 := by
  unfold Room at st
  exact ⟨by omega, by omega, fun _ _ _ => .inl (.inr (.inl (by omega)))⟩

def save3 (m : Ram) (s a b c : Addr) :=
  memStore (memStore (memStore m (s-8) a) (s-8-8) b) (s-8-8-8) c

theorem Room.three (h : Room s n) (enough : 24 ≤ n) :
    (s-8).toNat + 8 = s.toNat ∧ (s-8-8).toNat + 16 = s.toNat ∧
    (s-8-8-8).toNat + 24 = s.toNat := by
  have h₁ := (h.inode (by omega)).prev
  have t : Room s (16+8) := by unfold Room at h ⊢; omega
  have u := t.next
  have h₂ := (u.inode (by decide)).prev
  have v := Room.next (n := 8) u
  have h₃ := (v.inode (by decide)).prev
  unfold Room at h
  omega

theorem save3_frame (st : Room s n) (enough : 24 ≤ n) (m : Ram) (a b c : Addr) :
    RamWriteFrame m (save3 m s a b c) [⟨(s-8-8-8).toNat,24⟩] := by
  have := st.three enough
  unfold Room at st
  refine (((RamWriteFrame.refl _ _).memStore _ ?_).memStore _ ?_).memStore _ ?_ <;>
    exact KernelObjects.Ramfs.inRegions_head (by dsimp only; omega)

theorem save3_load (st : Room s n) (enough : 24 ≤ n) {m : Ram} {a b c p : Addr} {k : Nat}
    (low : p.toNat + k / 8 ≤ 0x629300) :
    memLoad (save3 m s a b c) p k = memLoad m p k := by
  have f := save3_frame st enough m a b c
  have := st.three enough
  unfold Room at st
  exact f.load_below (by decide : 0x629300 ≤ 2^64) (by simp; omega) low

theorem save3_words (st : Room s n) (enough : 24 ≤ n) (m : Ram) (a b c : Addr) :
    memLoad (save3 m s a b c) (s-8) 64 = a ∧
    memLoad (save3 m s a b c) (s-8-8) 64 = b ∧
    memLoad (save3 m s a b c) (s-8-8-8) 64 = c ∧
    memLoad (save3 m s a b c) s 64 = memLoad m s 64 := by
  have := st.three enough
  unfold Room at st
  unfold save3
  refine ⟨?_,?_,KernelObjects.Ramfs.memLoad_memStore_same64 _ _ _,?_⟩
  · rw [load_apart _ (by omega) (by omega) (by omega),
      load_apart _ (by omega) (by omega) (by omega),KernelObjects.Ramfs.memLoad_memStore_same64]
  · rw [load_apart _ (by omega) (by omega) (by omega),KernelObjects.Ramfs.memLoad_memStore_same64]
  · rw [load_apart _ (by omega) (by omega) (by omega),
      load_apart _ (by omega) (by omega) (by omega),load_apart _ (by omega) (by omega) (by omega)]

structure Saved (x : View) (s : Addr) (y : View) : Prop where
  pc : y.pc = 0x202206
  sp : y.regs[4] = s-8-8-8
  bp : y.regs[5] = s-8
  keep : KeepsRegs [4,5] x.regs y.regs
  ram : y.ram = save3 x.ram s x.regs[5] x.regs[3] x.regs[0]

theorem push (pc : x.pc = 0x202200) (sp : x.regs[4] = s) (st : Room s 40) :
    Cert 4 x (Saved x s) := by
  have t := Room.next (n := 32) st
  have u := Room.next (n := 24) t
  apply Cert.atPc pc
  slot_step ip202200 with [sp]
  · exact st.save (by decide)
  slot_step ip202201 with [sp]
  slot_step ip202204 with [sp]
  · exact t.save (by decide)
  slot_step ip202205 with [sp]
  · exact u.save (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp
  · simp
  · intro k hk free
    simp at free
    simp (disch := omega)
  · rfl

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
