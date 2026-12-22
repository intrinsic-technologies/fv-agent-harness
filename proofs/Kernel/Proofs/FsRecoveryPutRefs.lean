import Kernel.Proofs.FsRecoveryPutSites
import Kernel.Proofs.FsRecoverySlotInode
import Kernel.Proofs.KernelTables.RuntimeFdPutTables
import Kernel.Proofs.FsRecoveryForkBody

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (zext32_low)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {x : View} {j : Fin 128} {s dest : Addr}

theorem file (j : Fin 128) {off : Nat} (bound : off ≤ 8) :
    Inside Workspace (fileField j off) 4 := by
  unfold Inside
  rw [fileField_toNat (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => .inl (by omega)⟩

theorem extend_index (j : Fin 128) :
    (BitVec.ofNat 32 j.val).setWidth 64 = BitVec.ofNat 64 j.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat,BitVec.toNat_setWidth]
  omega

theorem field_ea (j : Nat) (off : Nat) :
    (BitVec.ofNat 64 (3*j) <<< 3) + BitVec.ofNat 64 (0x211d60 + off) =
      fileField j off := by
  rw [show BitVec.ofNat 64 (3*j) <<< 3 = BitVec.ofNat 64 (8*(3*j)) from scaled _,
    ← BitVec.ofNat_add,fileField,← BitVec.ofNat_add]
  change _ = BitVec.ofNat 64 (0x211d60+(24*j+off))
  congr 1
  omega

theorem refs_ea (j : Nat) :
    (BitVec.ofNat 64 (3*j) <<< 3) + 0x211d60#64 = fileField j 0 := field_ea j 0
theorem kind_ea (j : Nat) :
    (BitVec.ofNat 64 (3*j) <<< 3) + 0x211d64#64 = fileField j 4 := field_ea j 4
theorem obj_ea (j : Nat) :
    (BitVec.ofNat 64 (3*j) <<< 3) + 0x211d68#64 = fileField j 8 := field_ea j 8

def refs (m : Ram) (j : Fin 128) := memLoad m (fileField j 0) 32

def decremented (m : Ram) (j : Fin 128) := memStore m (fileField j 0) (refs m j - 1)

structure Found (x : View) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = 0x2021f1
  row : y.regs[0] = BitVec.ofNat 64 (3*j.val)
  count : y.regs[1] = (refs x.ram j).setWidth 64
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

theorem find (pc : x.pc = 0x2021e0) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 j.val)
    (live : (openFile x.ram j).refs ≠ 0) : Cert 5 x (Found x j) := by
  have nz : memLoad x.ram (fileField j 0) 32 ≠ 0 :=
    fun eq => live (congrArg BitVec.toNat eq)
  apply Cert.atPc pc
  slot_step ip2021e0 with [arg,extend_index]
  slot_step ip2021e2 with [Direct.FsRecovery.Fork.triple]
  slot_step ip2021e6 with [refs_ea]
  · exact (file j (by decide : 0 ≤ 8)).mono fun _ => Workspace.input
  slot_step ip2021ed with [Direct.PrepMap.test32,zext32_low]
  refine Cert.jcc ip2021ef 0x2021ff 0x2021f1 (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · exact (Direct.FsRecovery.Inode.branch32 _ _ _ _).trans (ite_eq_right nz)
  · simp
  · simp [refs]
  · intro k hk free
    simp at free
    simp (disch := omega)

theorem dec_branch (flags : StatusFlags) (v : BitVec 32) (yes no : Addr) :
    (if condHolds 4 (decSpec flags v).2 then yes else no) =
      if v = 1 then yes else no := by
  change (if v - 1 == 0 then yes else no) = _
  have eq : v - 1 = 0 ↔ v = 1 := by
    constructor
    · intro e
      have h := congrArg (fun a => a + 1) e
      simpa [BitVec.sub_add_cancel] using h
    · intro e; rw [e]; rfl
  simp only [beq_iff_eq,eq]

structure Dropped (x : View) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = if refs x.ram j = 1 then 0x202200 else 0x2021ff
  row : y.regs[0] = BitVec.ofNat 64 (3*j.val)
  keep : KeepsRegs [0,1,2] x.regs y.regs
  ram : y.ram = decremented x.ram j

theorem decrement {y : View} (h : Found x j y) : Cert 4 y (Dropped x j) := by
  apply Cert.atPc h.pc
  slot_step ip2021f1 with [h.row,refs_ea]
  slot_step ip2021f9 with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,h.count,zext32_low]
  slot_step ip2021fb with [zext32_low]
  · exact file j (by decide)
  refine Cert.jcc ip2021fd 0x202200 0x2021ff (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply Cert.done
  refine ⟨dec_branch _ _ _ _,?_,?_,?_⟩
  · simpa using h.row
  · apply (h.keep.mono (d := [0,1,2]) (by intro k hk; simp at hk ⊢; omega)).trans
    intro k hk free
    simp at free
    simp (disch := omega)
  · rw [h.ram]
    rfl

theorem dropRef (pc : x.pc = 0x2021e0) (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 j.val)
    (live : (openFile x.ram j).refs ≠ 0) : Cert 9 x (Dropped x j) :=
  (find pc arg live).bind (m := 4) fun _ h => decrement h

theorem shared {y : View} (st : Direct.FsRecovery.Inode.Stack s)
    (sp : x.regs[4] = s) (ret : memLoad x.ram s 64 = dest) (low : dest.toNat < 2^30)
    (h : Dropped x j y) (more : refs x.ram j ≠ 1) :
    Cert 1 y (fun z => z.pc = dest ∧ z.regs[4] = s+8 ∧
      KeepsRegs [0,1,2,4] x.regs z.regs ∧ z.ram = decremented x.ram j) := by
  have ip := h.pc.trans (ite_eq_right more)
  have rsp : y.sp = s := (h.keep 4 (by decide) (by decide)).trans sp
  have back : memLoad y.ram s 64 = dest := by
    have a := fileField_toNat (i := j.val) (off := 0) (by omega)
    unfold Direct.FsRecovery.Inode.Stack at st
    rw [h.ram,decremented,load_apart _ (by omega) (by omega) (by omega)]
    exact ret
  refine Cert.retTo ip2021ff dest low ip ?_ ?_ ?_
  · rw [rsp]; exact st.ret
  · rw [rsp]; exact back
  apply Cert.done
  refine ⟨rfl,?_,?_,h.ram⟩
  · simp [View.put,rsp]
  · apply (h.keep.mono (d := [0,1,2,4]) (by intro k hk; simp at hk ⊢; omega)).trans
    intro k hk free
    have ne : 4 ≠ k := fun eq => free (by simp [eq])
    simp [View.put,ne]

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
