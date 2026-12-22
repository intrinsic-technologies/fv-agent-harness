import Kernel.Proofs.FsRecoveryCloseAdvance

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {x : View} {i : Fin 16} {d : Fin 32} {execOnly : Bool}
  {s bp bx r14 dest : Addr}

open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs X86Proofs.Refine
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame saved_high)
variable {m : Ram} {j : Fin 128} {words : Nat} {v : BitVec 16}

def fileIndex (v : BitVec 16) : Fin 128 :=
  ⟨(v.toNat - 1) % 128, Nat.mod_lt _ (by decide)⟩

theorem index_handle (tables : FdTables m) (nz : handle m i d ≠ 0) :
    (handle m i d).toNat = (fileIndex (handle m i d)).val + 1 := by
  have bound := tables.slots i d
  rw [← number_eq] at bound
  have pos : (handle m i d).toNat ≠ 0 :=
    fun e => nz (BitVec.eq_of_toNat_eq e)
  simp only [fileIndex,Nat.mod_eq_of_lt (show (handle m i d).toNat - 1 < 128 by omega)]
  omega

theorem dec_handle (slot : v.toNat = j.val + 1) :
    v.setWidth 32 - 1#32 = BitVec.ofNat 32 j.val := by
  have lift : (v.setWidth 32).toNat = j.val + 1 := by
    rw [BitVec.toNat_setWidth,slot]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),lift,
      BitVec.toNat_ofNat]
  change j.val + 1 - 1 = j.val % 2^32
  omega

theorem saved_objects (st : Room s 48) (m : Ram) (dest : Addr) :
    Frame ObjectArea m (saved m s dest) := by
  intro a ha
  have b := (st.inode (by decide)).prev
  apply (saved_frame (st.inode (by decide)) m dest).outside
  simp only [outside_cons,outside_nil]
  unfold Room at st
  unfold ObjectArea at ha
  omega

theorem saved_tables (st : Room s 48) (m : Ram) (dest : Addr) :
    PreservesTables m (saved m s dest) := by
  apply tables_high (saved_frame (st.inode (by decide)) m dest)
  intro r hr
  have := saved_high (st.inode (by decide)) r hr
  omega

structure PutCall (x : View) (s dest : Addr) (j : Fin 128) (y : View) : Prop where
  pc : y.pc = 0x2021e0
  sp : y.regs[4] = s-8
  arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 j.val
  keep : KeepsRegs [4,7] x.regs y.regs
  ram : y.ram = saved x.ram s dest

theorem callPut (pc : x.pc = decPc execOnly) (sp : x.regs[4] = s) (st : Room s 48)
    (arg : x.regs[7] = v.setWidth 64) (slot : v.toNat = j.val + 1) :
    Cert 2 x (PutCall x s (backPc execOnly) j) := by
  cases execOnly
  · apply Cert.atPc (pc := 0x2022fa) pc
    slot_step ip2022fa with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,arg,handle_low,dec_handle slot]
    refine Cert.call ip2022fc 0x2021e0 0x202301 (by decide +kernel) rfl (by decide) rfl ?_ ?_
    all_goals try direct_normalize
    · rw [sp]; exact st.save (by decide)
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_⟩
    · simp [sp]
    · simp
    · intro k hk free
      simp at free
      simp (disch := omega)
    · rw [sp]
      rfl
  · apply Cert.atPc (pc := 0x202355) pc
    slot_step ip202355 with [Direct.RandomRun.dec32,Direct.RandomRun.dec_value,arg,handle_low,dec_handle slot]
    refine Cert.call ip202357 0x2021e0 0x20235c (by decide +kernel) rfl (by decide) rfl ?_ ?_
    all_goals try direct_normalize
    · rw [sp]; exact st.save (by decide)
    apply Cert.done
    refine ⟨rfl,?_,?_,?_,?_⟩
    · simp [sp]
    · simp
    · intro k hk free
      simp at free
      simp (disch := omega)
    · rw [sp]
      rfl

def callCost (m : Ram) (execOnly : Bool) (s bp bx : Addr) (j : Fin 128) :=
  2 + (putCost (saved m s (backPc execOnly)) (s-8) bp bx j + 1)

structure AfterPut (x : View) (execOnly : Bool) (s bp bx : Addr) (j : Fin 128)
    (words : Nat) (y : View) : Prop where
  pc : y.pc = nextPc execOnly
  keep : KeepsRegs [0,1,2,6,7] x.regs y.regs
  effect : PutEffect (saved x.ram s (backPc execOnly)) (s-8) bp bx j words y.ram

theorem loop_put (pc : x.pc = decPc execOnly) (sp : x.regs[4] = s) (st : Room s 48)
    (rbp : x.regs[5] = bp) (rbx : x.regs[3] = bx)
    (arg : x.regs[7] = v.setWidth 64) (slot : v.toNat = j.val + 1)
    (live : (openFile x.ram j).refs ≠ 0) (tables : FdTables x.ram)
    (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram) :
    Cert (callCost x.ram execOnly s bp bx j) x (AfterPut x execOnly s bp bx j words) := by
  unfold callCost
  apply (callPut pc sp st arg slot).bind
  intro y h
  have t := st.inode (by decide)
  have inv' : RamfsInv words y.ram := by
    rw [h.ram]
    exact inv.frame_high (saved_frame t _ _) (saved_high t)
  have tables' : FdTables y.ram := by
    rw [h.ram]
    exact (saved_tables st _ _).1 tables
  have live' : (openFile y.ram j).refs ≠ 0 := by
    rw [h.ram,same_file (saved_objects st _ _)]
    exact live
  have ret : memLoad y.ram (s-8) 64 = backPc execOnly := by
    rw [h.ram,saved]
    exact memLoad_memStore_same64 _ _ _
  have bp' := (h.keep 5 (by decide) (by decide)).trans rbp
  have bx' := (h.keep 3 (by decide) (by decide)).trans rbx
  have low : (backPc execOnly).toNat < 2^30 := by cases execOnly <;> decide
  have cert := ofile_put live' tables' hw inv' (Room.next (n := 40) st) low h.pc h.sp h.arg ret
  rw [h.ram,bp',bx'] at cert
  apply cert.bind
  intro z hz
  apply (after_call hz.pc).weaken
  rintro u ⟨ip,regs,ram⟩
  refine ⟨ip,?_,?_⟩
  · rw [regs]
    intro k hk free
    by_cases eq : k = 4
    · subst k
      rw [hz.sp,BitVec.sub_add_cancel,sp]
    simp at free
    exact (hz.keep k hk (by simp; omega)).trans (h.keep k hk (by simp; omega))
  · have e := hz.effect
    rw [h.ram,bp',bx'] at e
    rw [ram]
    exact e

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
