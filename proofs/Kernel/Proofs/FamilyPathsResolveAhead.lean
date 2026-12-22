import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.FsRunResolveScan
import Kernel.Proofs.FsRunResolveParsed
import X86Proofs.Program.Compose

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Peeking (x : View) (k : Nat) (ip : Addr) (y : View) : Prop where
  pc : y.pc = ip
  index : y.regs[0] = bump k
  rest : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

variable {x y z : View} {a : Addr} {k r j : Nat}

theorem eax_limit (hk : k ≤ 256) (back exit : Addr) :
    (if condHolds 5 (cmpSpec ((bump k).setWidth 32) 0x100#32) then back else exit) =
      if k = 256 then exit else back := by
  have val : (bump k).toNat = k := addr_nat (by omega)
  have equal : (bump k).setWidth 32 = 0x100#32 ↔ k = 256 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth,val] at this
      change k % 4294967296 = 256 at this
      omega
    · intro h
      subst h
      rfl
  rw [neq_branch]
  by_cases he : k = 256
  · subst he
    have eq : (bump 256).setWidth 32 = 0x100#32 := by decide
    simp [eq]
  · have ne : ¬ (bump k).setWidth 32 = 0x100#32 := fun e => he (equal.mp e)
    simp [ne,he]

theorem peek_enter (pc : x.pc = 0x204038) (pos : x.regs[13] = bump k) (hk : k < 256) :
    Cert 5 x (Peeking x k 0x204050) := by
  have low := SlotInit.move_low (k := k) (by omega)
  apply Cert.atPc pc
  slot_step ip204038 with [Direct.Form.move32X,pos,low]
  slot_step ip20403b with [Direct.PrepMap.cmpImm32X,pos]
  refine Cert.jcc ip204042 0x204066 0x204044 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  erw [below_limit hk]
  simp only [Bool.false_eq_true,ite_false]
  slot_step ip204044 with [Direct.Form.move32X,pos,low]
  slot_step ip204047 with []
  apply Cert.done
  refine ⟨rfl,by simp,?_,rfl⟩
  intro l hl free
  simp at free
  simp [Ne.symm free]

theorem peek_test (h : Peeking x k 0x204050 y)
    (reg : x.regs[12] = a) (buf : Buffer a) (hk : k < 256) :
    Cert 2 y (Peeking x k
      (if memLoad x.ram (a+bump k) 8 = 0x2f then 0x204057 else 0x204066)) := by
  have base := (h.rest 12 (by decide) (by decide)).trans reg
  apply Cert.atPc h.pc
  slot_step ip204050 with [Direct.Form.cmpMem8Imm8X,Direct.Form.memCmp,
    Direct.Form.memCmpByte,h.index,base,h.ram]
  · exact buf.input hk
  refine Cert.jcc ip204055 0x204066 0x204057 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,h.index,h.rest,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  simp

theorem peek_next (h : Peeking x k 0x204057 y) (lt : k+1 < 256) :
    Cert 3 y (Peeking x (k+1) 0x204050) := by
  apply Cert.atPc h.pc
  slot_step ip204057 with [Direct.Form.inc64,h.index,bump_next]
  slot_step ip20405a with [Direct.Form.cmp3D,Direct.PrepPci.cmpEax,bump_next]
  refine Cert.jcc ip20405f 0x204050 0x204061 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,h.ram⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact (eax_limit (k := k+1) (by omega) _ _).trans (ite_eq_right (Nat.ne_of_lt lt))
  · intro l hl free
    have ne : 0 ≠ l := fun eq => free (by simp [eq])
    simpa [ne] using h.rest l hl free

theorem peek_loop (h : Peeking x k 0x204050 y)
    (reg : x.regs[12] = a) (buf : Buffer a) (run : Slashes x.ram a k r) :
    Cert (5*(r-k)+2) y (Peeking x r 0x204066) := by
  suffices ∀ fuel, r ≤ k+fuel → Cert (5*(r-k)+2) y (Peeking x r 0x204066) from
    this r (by omega)
  intro fuel
  induction fuel generalizing y k with
  | zero =>
    intro bound
    have le := run.le
    have eq : k = r := by omega
    subst k
    have step := peek_test h reg buf run.small
    rw [ite_eq_right run.stop] at step
    simpa using step
  | succ fuel ih =>
    intro bound
    have le := run.le
    have lim := run.small
    have step := peek_test h reg buf (by omega)
    by_cases same : k = r
    · subst k
      rw [ite_eq_right run.stop] at step
      simpa using step
    have lt : k < r := by omega
    rw [ite_eq_left (run.run k (Nat.le_refl _) lt)] at step
    rw [show 5*(r-k)+2 = 2+(3+(5*(r-(k+1))+2)) by omega]
    refine step.bind fun _ branch => ?_
    refine (peek_next branch (by omega)).bind fun _ next => ?_
    exact ih next (run.tail lt) (by omega)

def finalFlag (m : Ram) (a : Addr) (r : Nat) : BitVec 8 :=
  if memLoad m (a+bump r) 8 = 0 then 1 else 0

structure Peeked (x : View) (r : Nat) (z : View) : Prop where
  pc : z.pc = 0x20407b
  flag : z.regs[11].setWidth 8 = finalFlag x.ram x.regs[12] r
  rest : KeepsRegs [0,11] x.regs z.regs
  ram : z.ram = x.ram

theorem peek_exit (h : Peeking x r 0x204066 y) (buf : Buffer x.regs[12]) (hr : r < 256) :
    Cert 6 y (Peeked x r) := by
  have base := h.rest 12 (by decide) (by decide)
  have low := SlotInit.move_low (k := r) (by omega)
  apply Cert.atPc h.pc
  slot_step ip204066 with [PrepCert.Form.immByteX,Direct.PrepParams.byteWrite]
  slot_step ip204069 with [Direct.Form.cmp3D,Direct.PrepPci.cmpEax,h.index]
  refine Cert.jcc ip20406e 0x20407b 0x204070 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  erw [below_limit hr]
  simp only [Bool.false_eq_true,ite_false]
  slot_step ip204070 with [Direct.Form.move32,h.index,low]
  slot_step ip204072 with [Direct.Form.cmpMem8Imm8X,Direct.Form.memCmp,
    Direct.Form.memCmpByte,h.index,base,h.ram,low]
  · exact buf.input hr
  slot_step ip204077 with [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_⟩
  · have zf : ∀ b : BitVec 8, condHolds 4 (cmpSpec b 0#8) = (b == 0#8) :=
      fun b => cmpSpec_ZF b 0#8
    simp [finalFlag,setccSpec]
    split <;> simp_all [X86Proofs.setWidth_mergeGPR8]
  · intro l hl free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2,h.rest l hl (by simp; omega)]
  · simp

theorem peek (pc : x.pc = 0x204038) (pos : x.regs[13] = bump k)
    (buf : Buffer x.regs[12]) (run : Slashes x.ram x.regs[12] k r) :
    Cert (5+((5*(r-k)+2)+6)) x (Peeked x r) := by
  have le := run.le
  have small := run.small
  exact (peek_enter pc pos (by omega)).bind fun _ h =>
    (peek_loop h rfl buf run).bind fun _ g => peek_exit g buf small

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
