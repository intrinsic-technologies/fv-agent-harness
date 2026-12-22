import Kernel.Proofs.FsRunResolveFirst
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def cwd (m : Ram) (i : Fin 16) := memLoad m (proc lm i + 724) 32

def startAt (m : Ram) (i : Fin 16) (b : BitVec 8) : BitVec 32 :=
  if b = 0x2f then 0 else cwd m i

def selectCost (b : BitVec 8) : Nat := if b = 0x2f then 3 else 5

structure Selected (y : View) (cur : BitVec 32) (z : View) : Prop where
  pc : z.pc = 0x203f6a
  curReg : z.regs[8] = cur.setWidth 64
  keep : KeepsRegs [0,8] y.regs z.regs
  ram : z.ram = y.ram

variable {x y z : View} {s ret a : Addr} {i : Fin 16} {j : Nat} {b : BitVec 8}

theorem cwd_addr (i : Fin 16) :
    (proc lm i + 724).toNat = 0x20d210 + 912*i.val+724 := by
  have pos : (proc lm i).toNat = 0x20d210 + 912*i.val :=
    addr_nat (n := 0x20d210+912*i.val) (by omega)
  exact (addr_sum (proc lm i) 724 (by omega)).trans (by rw [pos])

theorem cwd_area (i : Fin 16) : Inside Inputs (proc lm i + 724) 4 := by
  unfold Inside
  rw [cwd_addr]
  exact ⟨by omega,by omega,fun _ _ _ => Workspace.input (.inl ⟨by omega,by omega⟩)⟩

theorem Copied.cwd (c : Copied x s ret y) (st : Stack s) (buf : Buffer x.regs[2]) (i : Fin 16) :
    Resolve.cwd y.ram i = Resolve.cwd x.ram i := by
  have lo := st.lo
  have high := buf.1
  apply c.frame.load (n := 32) (a := proc lm i+724)
  unfold Inside OutsideCopy Window
  rw [cwd_addr]
  exact ⟨by omega,by omega,by intro p _ _; omega⟩

theorem startAt.bound {m : Ram} (ok : (cwd m i).toNat < 256) (b : BitVec 8) :
    (startAt m i b).toNat < 256 := by
  unfold startAt
  split
  · decide
  · exact ok

theorem slash (pc : y.pc = 0x203f57) (ax : y.regs[0] = b.setWidth 64) :
    Cert 3 y (fun z => z.pc = (if b = 0x2f then 0x203f6a else 0x203f5f) ∧
      z.regs[8] = 0 ∧ KeepsRegs [0,8] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip203f57 with [Direct.PrepCert.Form.xor32X]
  slot_step ip203f5a with [ax]
  refine Cert.jcc ip203f5d 0x203f6a 0x203f5f (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je,beq_iff_eq]
    have wide : b.setWidth 32 = 0x2f#32 ↔ b = 0x2f#8 := by bv_omega
    simp [wide]
  · intro k hk free
    simp at free
    simp [Ne.symm free.2]

theorem relative (pc : z.pc = 0x203f5f) (bp : z.regs[5] = s+176) (st : Stack s)
    (savedProc : memLoad z.ram (s+96#64) 64 = proc lm i) :
    Cert 2 z (Selected z (cwd z.ram i)) := by
  apply Cert.atPc pc
  slot_step ip203f5f with [bp,BitVec.add_assoc,savedProc]
  · exact (st.area.sub 96 8 (by decide)).mono fun _ => Workspace.input
  slot_step ip203f63 with [Direct.RandomRun.load32X,savedProc]
  · exact cwd_area i
  refine .done ⟨rfl,?_,?_,rfl⟩
  · simp [cwd]
  · intro k hk free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem select (c : Copied x s ret y) (st : Stack s) (buf : Buffer x.regs[2])
    (caller : x.regs[7] = proc lm i) (f : First y x.regs[2] j z) (ne : j ≠ 0) :
    let b := memLoad y.ram x.regs[2] 8
    Cert (selectCost b) z (Selected y (startAt x.ram i b)) := by
  dsimp only
  have run := slash (f.pc.trans (ite_eq_right ne)) f.ax
  have keep : KeepsRegs [0,8] y.regs z.regs := f.rest.mono (by simp)
  unfold selectCost startAt
  by_cases abs : memLoad y.ram x.regs[2] 8 = 0x2f
  · rw [ite_eq_left abs,ite_eq_left abs]
    refine run.weaken ?_
    rintro u ⟨pc,r8,regs,ram⟩
    exact ⟨pc.trans (ite_eq_left abs),r8,keep.trans regs,ram.trans f.ram⟩
  rw [ite_eq_right abs,ite_eq_right abs]
  refine run.bind (m := 2) ?_
  rintro u ⟨pc,_,regs,ram⟩
  have same := ram.trans f.ram
  have bp := ((keep.trans regs) 5 (by decide) (by decide)).trans c.bp
  have savedProc : memLoad u.ram (s+96) 64 = proc lm i := by rw [same,c.caller,caller]
  refine (relative (pc.trans (ite_eq_right abs)) bp st savedProc).weaken ?_
  intro v result
  exact ⟨result.pc,by rw [result.curReg,same,c.cwd st buf],(keep.trans regs).trans result.keep,
    result.ram.trans same⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
