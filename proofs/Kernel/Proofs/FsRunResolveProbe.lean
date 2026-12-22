import Kernel.Proofs.FsRunResolveComponent
import Kernel.Proofs.FsRunResolveComponentSites
import Kernel.Proofs.FsRunResolveScanSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Collecting (x : View) (s : Addr) (cur : BitVec 32) (k t : Nat) (y : View) : Prop
    extends Cursor x s cur k y where
  count : y.regs[1] = bump t

structure Probe (x : View) (s : Addr) (cur : BitVec 32) (k t : Nat)
    (m : Ram) (b : BitVec 8) (ip : Addr) (y : View) : Prop
    extends Collecting x s cur k t y where
  pc : y.pc = ip
  dl : y.regs[2] = b.setWidth 64
  ram : y.ram = m

variable {x y z : View} {s ip : Addr} {cur : BitVec 32} {k t : Nat} {m : Ram} {b : BitVec 8}

theorem collect (pc : y.pc = 0x203fe2) (h : Cursor x s cur k y) :
    Cert 4 y (fun z => z.pc = 0x203ff0 ∧ Collecting x s cur k 0 z ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip203fe2 with []
  slot_step ip203fe7 with [Direct.PrepMap.sub32]
  slot_step ip203fe9 with []
  slot_step ip203feb with []
  apply Cert.done
  refine ⟨rfl,⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,rfl⟩
  all_goals simp [h.sp,h.bp,h.buf,h.name,h.curReg,h.pos,h.ino,h.dir,bump]

theorem probe_zero (pc : y.pc = 0x203ff0) (h : Collecting x s cur k t y)
    (buf : Buffer x.regs[2]) (hk : k < 256) (byte : memLoad y.ram (x.regs[2]+bump k) 8 = b) :
    Cert 3 y (Probe x s cur k t y.ram b (if b = 0 then 0x204030 else 0x203ff9)) := by
  apply Cert.atPc pc
  slot_step ip203ff0 with [PrepCopyPipe.read8X,h.buf,h.pos,byte]
  · exact buf.input hk
  slot_step ip203ff5 with [Direct.PrepMap.test32]
  refine Cert.jcc ip203ff7 0x204030 0x203ff9 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,by simp,rfl⟩
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp [h.sp,h.bp,h.buf,h.name,h.curReg,h.pos,h.ino,h.dir,h.count]
  ·
    simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq]
    split <;> split <;> first | rfl | (exfalso; bv_omega)

theorem probe_slash (h : Probe x s cur k t m b 0x203ff9 y) :
    Cert 2 y (Probe x s cur k t m b (if b = 0x2f then 0x204030 else 0x203ffe)) := by
  apply Cert.atPc h.pc
  slot_step ip203ff9 with [h.dl]
  refine Cert.jcc ip203ffc 0x204030 0x203ffe (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨⟨⟨h.sp,h.bp,h.buf,h.name,h.curReg,h.pos,h.ino,h.dir⟩,h.count⟩,?_,h.dl,h.ram⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
  split <;> split <;> first | rfl | (exfalso; bv_omega)

theorem probe_limit (h : Probe x s cur k t m b 0x203ffe y) (fit : t ≤ 60) :
    Cert 2 y (Probe x s cur k t m b (if t = 60 then 0x203f80 else 0x204008)) := by
  apply Cert.atPc h.pc
  slot_step ip203ffe with [h.count]
  refine Cert.jcc32 ip204002 0x203f80 0x204008 (by decide +kernel) rfl (by decide) rfl (.done ?_)
  refine ⟨⟨⟨h.sp,h.bp,h.buf,h.name,h.curReg,h.pos,h.ino,h.dir⟩,h.count⟩,?_,h.dl,h.ram⟩
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
  have val : (bump t).toNat = t := addr_nat (by omega)
  have eq : bump t = 60#64 ↔ t = 60 := by rw [addr_eq,val] <;> rfl
  change (if bump t = 60#64 then 0x203f80#64 else 0x204008#64) =
    (if t = 60 then 0x203f80#64 else 0x204008#64)
  simp only [eq]

theorem probe_letter (pc : y.pc = 0x203ff0) (h : Collecting x s cur k t y)
    (buf : Buffer x.regs[2]) (hk : k < 256) (fit : t ≤ 60)
    (byte : memLoad y.ram (x.regs[2]+bump k) 8 = b) (v : letter b) :
    Cert 7 y (Probe x s cur k t y.ram b (if t = 60 then 0x203f80 else 0x204008)) := by
  have test := probe_zero pc h buf hk byte
  rw [ite_eq_right v.1] at test
  refine test.bind (m := 4) fun _ u => ?_
  have slash := probe_slash u
  rw [ite_eq_right v.2] at slash
  exact slash.bind fun _ w => probe_limit w fit

theorem probe_stop (pc : y.pc = 0x203ff0) (h : Collecting x s cur k t y)
    (buf : Buffer x.regs[2]) (hk : k < 256)
    (byte : memLoad y.ram (x.regs[2]+bump k) 8 = b) (stop : b = 0 ∨ b = 0x2f) :
    Cert (if b = 0 then 3 else 5) y (Probe x s cur k t y.ram b 0x204030) := by
  have test := probe_zero pc h buf hk byte
  by_cases nul : b = 0
  · rw [ite_eq_left nul] at test ⊢
    exact test
  rw [ite_eq_right nul] at test ⊢
  have slash := stop.resolve_left nul
  refine test.bind (m := 2) fun _ r => ?_
  have step := probe_slash r
  rw [ite_eq_left slash] at step
  exact step

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
