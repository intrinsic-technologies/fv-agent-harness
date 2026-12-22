import Kernel.Proofs.ProcRecoveryValidateStack
import Kernel.Proofs.ProcRecoveryPreserve
import Kernel.Proofs.DirectExtra

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Sized (s src info : Addr) (x y : View) : Prop where
  pc : y.pc = if (elfSrcSize x.ram src).toNat < 64 then 0x206198 else 0x205f23
  sp : y.regs[4] = s+32
  bp : y.regs[5] = s+144
  error : y.regs[3] = negEnoexec
  di : y.regs[7] = src
  si : y.regs[6] = info
  mem : y.ram = initial s x

structure Selected (s src info : Addr) (x y : View) : Prop where
  pc : y.pc = if elfSrcKind x.ram src = 0 then 0x205f4d else 0x205f2b
  sp : y.regs[4] = s+32
  bp : y.regs[5] = s+144
  error : y.regs[3] = negEnoexec
  di : y.regs[7] = src
  r13 : y.regs[13] = info
  mem : y.ram = initial s x

variable {s ret src info : Addr} {x y : View}

theorem testSize (h : Caller s ret src info x) (a : UserCopy.Pushed 0x205f00 (s+104) x y) :
    Cert 4 y (Sized s src info x) := by
  have di := (a.regs 7 (by decide) (by decide)).trans h.di
  have si := (a.regs 6 (by decide) (by decide)).trans h.si
  have size : memLoad y.ram (src + 16#64) 64 = elfSrcSize x.ram src := by
    rw [a.mem]
    exact size_frame h.descriptorFrame h.input.2.1 h.input.1
  apply Cert.atPc (show y.pc = 0x205f0d from a.pc)
  extra_step ip205f0d with [a.sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  reg_step ip205f11 with [Form.signed32]
  extra_step ip205f18 with [di,size]
  · exact h.input.sub 16 8 (by decide)
  direct_jcc32 ip205f1d to 0x206198 else 0x205f23
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,a.mem⟩
  · have eq (v : Addr) : condHolds 2#4 (cmpSpec v 64#64) = decide (v.toNat < 64) := by
      change condHolds 2 (cmpSpec v 64) = _
      rw [condHolds_2,cmpSpec_CF]
      rfl
    simp [eq]
  · simp
  · simp [a.bp,BitVec.add_assoc]
  · simp [negEnoexec]
  · simpa using di
  · simpa using si

theorem sized (h : Caller s ret src info x) : Cert 11 x (Sized s src info x) :=
  (save h).bind (m := 4) fun _ a => testSize h a

theorem small (h : Caller s ret src info x) (lt : (elfSrcSize x.ram src).toNat < 64) :
    Cert 20 x (fun z => z.regs[0] = negEnoexec ∧ z.ram = initial s x ∧
      ∃ y, Sized s src info x y ∧ Returned s ret x y z) := by
  refine (sized h).bind (m := 9) fun y a => ?_
  have pc : y.pc = 0x206198 := by rw [a.pc,ite_eq_left lt]
  exact (leave h pc a.sp (a.mem.symm ▸ h.words)).weaken fun _ r =>
    ⟨r.ax.trans a.error,r.mem.trans a.mem,y,a,r⟩

theorem select (h : Caller s ret src info x) (a : Sized s src info x y)
    (len : 64 ≤ (elfSrcSize x.ram src).toNat) : Cert 3 y (Selected s src info x) := by
  have pc : y.pc = 0x205f23 := by rw [a.pc,ite_eq_right (Nat.not_lt.mpr len)]
  have kind : memLoad y.ram src 32 = elfSrcKind x.ram src := by
    rw [a.mem]
    exact h.descriptorFrame.load (n := 32)
      ⟨by have := h.fits; omega,h.input.2.1,fun _ l u => ⟨l,by omega⟩⟩
  apply Cert.atPc pc
  direct_step ip205f23
  reg_step ip205f26 with [ProcessRun.cmpDword,a.di,kind]
  · exact ⟨by have := h.fits; omega,h.input.2.1,fun p l u => h.input.2.2 p l (by omega)⟩
  direct_jcc ip205f29 to 0x205f4d else 0x205f2b
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,a.mem⟩
  · have eq (v : BitVec 32) : condHolds 4#4 (cmpSpec v 0#32) = (v == 0#32) := by
      change condHolds 4 (cmpSpec v 0) = (v == 0)
      rw [condHolds_4,cmpSpec_ZF]
    simp [eq]
  · simpa using a.sp
  · simpa using a.bp
  · simpa using a.error
  · simpa using a.di
  · simpa using a.si

theorem enter (h : Caller s ret src info x) (len : 64 ≤ (elfSrcSize x.ram src).toNat) :
    Cert 14 x (Selected s src info x) :=
  (sized h).bind (m := 3) fun _ a => select h a len

end Kernel.Proofs.Direct.ProcRecovery.Validate
