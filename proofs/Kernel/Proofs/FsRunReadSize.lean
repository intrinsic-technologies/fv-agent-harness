import Kernel.Proofs.FsRunReadStack
import Kernel.Proofs.FsRecoveryInodeEntry
import X86Proofs.Refine.Lemma.Norm

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def eof (x : View) (i : Nat) := (inoSize x.ram i).toNat ≤ x.regs[6].toNat

instance (x : View) (i : Nat) : Decidable (eof x i) := by unfold eof; infer_instance

def length (x : View) (i : Nat) :=
  min ((inoSize x.ram i).toNat - x.regs[6].toNat) x.regs[1].toNat

structure Compared (x : View) (s : Addr) (i : Nat) (y : View) : Prop where
  pc : y.pc = if eof x i then 0x20344f else 0x2033ab
  sp : y.regs[4] = s+16
  bp : y.regs[5] = s+64
  ax : y.regs[0] = inoSize x.ram i - x.regs[6]
  base : y.regs[13] = bump (8296*i)
  rest : KeepsRegs [0,4,5,13] x.regs y.regs
  ram : y.ram = saved s x

variable {x y : View} {s : Addr} {i : Nat}

theorem size_saved (st : Stack s) (hi : i < 256) (h : Pushed x s y) :
    memLoad y.ram (inodeAddr i + 8#64) 64 = inoSize x.ram i := by
  have bounds := inodeAddr_bounds hi
  have lo := st.lo
  rw [h.ram]
  apply (saved_frame x st).load
  apply Inside.plus (by omega) (by omega)
  intro a _ ub overlap
  unfold Window at overlap
  omega

theorem eof_branch (size off : Addr) (yes no : Addr) :
    (if condHolds 6 (subSpec size off).2 then yes else no) =
      if size.toNat ≤ off.toNat then yes else no := by
  rw [condHolds_6,Refine.subSpec_CF,Refine.subSpec_ZF,Refine.toNat_lt_or_beq]
  simp only [decide_eq_true_eq]

theorem compare (st : Stack s) (hi : i < 256) (h : Pushed x s y)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 5 y (Compared x s i) := by
  have idx := (congrArg (fun r : Addr => r.setWidth 32) (h.rest 7 (by decide) (by decide))).trans arg
  have off := h.rest 6 (by decide) (by decide)
  apply Cert.atPc h.pc
  slot_step ip203392 with []
  slot_step ip203394 with [Direct.FsRecovery.Inode.scale hi idx]
  slot_step ip20339b with [Direct.FsRecovery.Inode.size_ea,size_saved st hi h]
  · exact ((Direct.FsRecovery.Inode.inode hi).sub 8 8 (by decide)).mono fun _ => .inl
  slot_step ip2033a2 with [Direct.UserMap.sub64,off]
  refine Cert.jcc32 ip2033a5 0x20344f 0x2033ab (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply Cert.done
  refine ⟨eof_branch _ _ _ _,?_,?_,?_,?_,?_,h.ram⟩
  · simpa using h.sp
  · simpa using h.bp
  · simp
  · simp [bump]
  · intro k hk free
    have a : 0 ≠ k := fun eq => free (by simp [eq])
    have b : 13 ≠ k := fun eq => free (by simp [eq])
    have c : k ∉ [4,5] := by simp at free ⊢; omega
    simpa [a,b] using h.rest k hk c

theorem start (st : Stack s) (hi : i < 256) (pc : x.pc = 0x203380)
    (sp : x.regs[4] = s+72) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i) :
    Cert 14 x (Compared x s i) :=
  (push pc sp st).bind (m := 5) (fun _ h => compare st hi h arg)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
