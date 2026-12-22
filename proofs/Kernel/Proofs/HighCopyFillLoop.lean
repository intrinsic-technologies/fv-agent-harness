import Kernel.Proofs.HighCopyReturn
import Kernel.Proofs.Fill
import Kernel.Proofs.BusMemoryHigh

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

structure FillCaller (s ret dst d : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206ef0
  sp : x.regs[4] = s+8
  arg : x.regs[7] = dst
  len : x.regs[2] = bump n
  high : n ≠ 0 → BusMemory.High dst d n
  present : ∀ i, i < n → (peek x.ram (d + bump i)).isSome
  stack : Inside Workspace s 16
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

structure FillPost (s ret dst d : Addr) (n : Nat) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  ptr : y.regs[0] = dst
  index : y.regs[1] = if n = 0 then x.regs[1] else bump n
  regs : KeepsRegs [0,1,4] x.regs y.regs
  flags : n ≠ 0 → y.flags = (cmpSpec (bump n) (bump n)).store x.flags
  empty : n = 0 → ∃ af, y.flags = (testSpec af 0#64 0#64).store x.flags
  filled : Bytes y.ram d.toNat n (fun _ => Fill.value x)
  frame : Frame (outside s d n) x.ram y.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

structure FillLoop (x : View) (s dst d : Addr) (n i : Nat) (y : View) : Prop where
  pc : y.pc = Fill.next n i
  ptr : y.regs[0] = dst
  index : y.regs[1] = if n = 0 then x.regs[1] else bump i
  len : y.regs[2] = bump n
  sp : y.regs[4] = s
  regs : KeepsRegs [5,0,1,4] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  exit : 0 < i → y.flags = (cmpSpec (bump n) (bump i)).store x.flags
  empty : n = 0 → ∃ af, y.flags = (testSpec af 0#64 0#64).store x.flags
  filled : Bytes y.ram d.toNat i (fun _ => Fill.value x)
  frame : Frame (Fill.away d n) (memStore x.ram s x.regs[5]) y.ram
  keep : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome

variable {s ret dst d : Addr} {n i : Nat} {x y : View}

theorem fill_start_high (h : FillCaller s ret dst d n x) :
    Cert (5+Fill.setup n) x (FillLoop x s dst d n 0) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  have area : Inside Workspace s 8 := off ▸ saved h.sp h.stack
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  by_cases he : n = 0
  · subst n
    change Cert 5 _ _
    apply Cert.atPc h.pc
    fill_entry [off,h.arg,h.len]
    apply Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun _ => ⟨_,rfl⟩,fun _ hi => by omega,
      Frame.refl _,memStore_isSome _ _ _⟩
    · simp [form,Fill.next,bump]
    · simp
    · simp
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨bp,ne,_,sp⟩ := keep
      simp [Ne.symm ne,Ne.symm sp,Ne.symm bp]
  · have bound := (h.high he).hi
    have ne : bump n ≠ 0 := by
      intro eq
      have t := congrArg BitVec.toNat eq
      rw [bump,addr_nat (by omega)] at t
      change n = 0 at t
      omega
    rw [Fill.setup,ite_eq_right he]
    apply Cert.atPc h.pc
    fill_entry [off,h.arg,h.len]
    simp only [form,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
    fill_start []
    apply Cert.done
    refine ⟨?_,?_,?_,?_,?_,?_,⟨_,rfl⟩,by omega,fun e => False.elim (he e),
      fun _ hi => by omega,Frame.refl _,memStore_isSome _ _ _⟩
    · simp [Fill.next,Ne.symm he]
    · simp
    · simp [he,bump]
    · simp [h.len]
    · simp
    · intro j hj keep
      simp at keep
      obtain ⟨bp,na,nc,sp⟩ := keep
      simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp]

theorem fill_log {p : Addr} {v : UInt8}
    (mem : (p,v) ∈ (Write.store (d+bump i) (Fill.value x).toBitVec).journal) :
    p = d+bump i ∧ v = Fill.value x := by
  obtain ⟨j,hj,rfl,rfl⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  have zero : j = 0 := by omega
  subst j
  simp [storedByte]

theorem fill_tail (h : FillCaller s ret dst d n x) (hi : i < n)
    (loop : FillLoop x s dst d n i y) :
    Cert 3 ⟨0x206f04,y.regs,y.flags,memStore y.ram (d+bump i) (Fill.value x).toBitVec⟩
      (FillLoop x s dst d n (i+1)) := by
  have bound := (h.high (by omega)).hi
  have index : y.regs[1] = bump i := loop.index.trans (ite_eq_right (by omega))
  reg_step Fill.ip206f04 with [index,loop.len,bump_next]
  byte_step Fill.ip206f07 with [index,loop.len,bump_next]
  direct_jcc Fill.ip206f0a to 0x206f00 else 0x206f0c
  apply Cert.done
  obtain ⟨f,eq⟩ := loop.flags
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by omega,?_,?_,?_⟩
  · exact Fill.reversed hi (by omega)
  · simp [loop.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [loop.len]
  · simp [loop.sp]
  · intro j hj keep
    have ne : 1 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact loop.regs j hj keep
  · rw [eq,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro _
    rw [eq,Form.overwrite]
  · exact Fill.extend (a := d) (f := fun _ => Fill.value x) (i := i) (by omega) loop.filled
  · have addr : (d+bump i).toNat = d.toNat + i := addr_sum _ _ (by omega)
    exact Frame.afterWrite _ (d+bump i) (Fill.value x).toBitVec loop.frame (by omega)
      fun _ out lo up => out (by unfold Window; omega)
  · exact fun p hp => memStore_isSome _ _ _ p (loop.keep p hp)

theorem fill_restore (h : FillCaller s ret dst d n x) (loop : FillLoop x s dst d n n y) :
    Cert 2 y (FillPost s ret dst d n x) := by
  have pc : y.pc = 0x206f0c := loop.pc.trans (by simp [Fill.next])
  have sep : n ≠ 0 → Separate s 16 d n := by
    intro ne
    have := h.stack.1
    have := (h.high ne).lo
    have := (h.high ne).hi
    unfold Separate
    omega
  refine (restore Fill.ip206f0c Fill.ip206f0d pc loop.sp h.stack
    h.target h.fetch sep loop.frame).weaken fun z r => ?_
  refine ⟨r.pc,r.sp,(r.regs 0 (by decide) (by decide)).trans loop.ptr,
    (r.regs 1 (by decide) (by decide)).trans loop.index,r.kept loop.regs (by decide),
    fun ne => r.flags.trans (loop.exit (by omega)),?_,?_,?_,?_⟩
  · rw [r.flags]; exact loop.empty
  · rw [r.ram]; exact loop.filled
  · rw [r.ram]; exact framed h.stack loop.frame
  · rw [r.ram]; exact loop.keep

end Kernel.Proofs.Direct.HighCopy
