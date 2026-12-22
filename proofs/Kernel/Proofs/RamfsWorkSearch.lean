import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsSites
import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {x y : View}

def workSpill (m : Ram) := memStore m 0x123ffa0 2#64

structure WorkScan (x : View) (i dst : Addr) (y : View) : Prop where
  pc : y.pc = 0x203a10
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  bx : y.regs[3] = i
  dest : y.regs[12] = dst
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  mem : y.ram = workSpill x.ram

theorem workBegin (pc : x.pc = 0x2039f5) (sp : x.regs[4] = 0x123ff90)
    (bp : x.regs[5] = 0x123ffd0) (si : x.regs[6] = 2) :
    GuardCert 4 x (WorkScan x 1 0x224b70) := by
  apply GuardCert.atPc pc
  journal_rf_work_entry [sp,bp,si]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [sp]
  · simp [bp]
  · simp
  · simp
  · intro j hj hi
    simp (disch := omega)
  · simp [workSpill]

private theorem workTest (af : Bool) (a : Addr) :
    condHolds 5#4 (testSpec af a a) = !(a == 0#64) := by
  change (!(a &&& a == 0#64)) = _
  rw [BitVec.and_self]

theorem workOccupied {i d : Addr} (h : WorkScan x i d y)
    (a v : Addr) (address : i * 0x2068#64 + 0x222ae0#64 = a)
    (safe : Inside Inputs a 8) (read : memLoad (workSpill x.ram) a 64 = v)
    (busy : v ≠ 0#64) (more : i+1#64 ≠ 0x100#64) :
    GuardCert 10 y (WorkScan x (i+1) (d+0x2068)) := by
  have cell : memLoad y.ram a 64 = v := by rw [h.mem,read]
  have equal (af : Bool) : condHolds 4#4 (testSpec af v v) = (v == 0#64) :=
    Form.test_equal _ _
  have cmp (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch _ _
  apply GuardCert.atPc h.pc
  journal_rf_work_test [h.bx,address,cell]
  simp [workTest,busy]
  journal_rf_work_found [h.bx,cell]
  simp [equal,busy]
  journal_rf_work_skip [h.bx,h.dest]
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,h.mem⟩
  · simp [cmp,more]
  · simp [h.sp]
  · simp [h.bp]
  · simp
  · simp
  · intro j hj hi
    simp (disch := omega) [h.high]

structure WorkFree (x y : View) : Prop where
  pc : y.pc = 0x203a23
  sp : y.regs[4] = 0x123ff90
  bp : y.regs[5] = 0x123ffd0
  bx : y.regs[3] = 3
  dest : y.regs[12] = 0x228c40
  off : y.regs[13] = 0x6138
  found : y.regs[15] = 0
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  mem : y.ram = workSpill x.ram

theorem workFree (h : WorkScan x 3 0x228c40 y)
    (vacant : memLoad (workSpill x.ram) 0x228c18 64 = 0) :
    GuardCert 4 y (WorkFree x) := by
  have cell : memLoad y.ram 0x228c18#64 64 = 0#64 := by rw [h.mem]; exact vacant
  apply GuardCert.atPc h.pc
  journal_rf_work_test [h.bx,cell]
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.mem⟩
  · simp [workTest]
  · simp [h.sp]
  · simp [h.bp]
  · simp [h.bx]
  · simp [h.dest]
  · simp
  · simp
  · intro j hj hi
    simp (disch := omega) [h.high]

theorem workSearch (pc : x.pc = 0x2039f5) (sp : x.regs[4] = 0x123ff90)
    (bp : x.regs[5] = 0x123ffd0) (si : x.regs[6] = 2)
    (one : memLoad x.ram 0x224b48 64 = 2) (two : memLoad x.ram 0x226bb0 64 = 3)
    (vacant : memLoad x.ram 0x228c18 64 = 0) : GuardCert (4 + (10 + (10 + 4))) x (WorkFree x) := by
  refine (workBegin pc sp bp si).bind fun _ a => ?_
  have first := workOccupied a 0x224b48 2 rfl (by direct_bounds)
    (by direct_readback [workSpill]; exact one) (by decide) (by decide)
  refine first.bind fun _ b => ?_
  have second := workOccupied b 0x226bb0 3 rfl (by direct_bounds)
    (by direct_readback [workSpill]; exact two) (by decide) (by decide)
  refine second.bind fun _ c => workFree c ?_
  direct_readback [workSpill]
  exact vacant

def workStack (m : Ram) := memStore (workSpill m) 0x123ff88 0x203a39#64

structure WorkCalling (x y : View) : Prop where
  call : Fill.Caller 0x123ff80 0x203a39 0x228c18 0x2068 y
  zero : Fill.value y = 0
  bp : y.regs[5] = 0x123ffd0
  bx : y.regs[3] = 3
  dest : y.regs[12] = 0x228c40
  off : y.regs[13] = 0x6138
  base : y.regs[14] = 0x228c18
  found : y.regs[15] = 0
  high : ∀ j : Nat, ∀ h : j < 32, 16 ≤ j → y.regs[j] = x.regs[j]
  mem : y.ram = workStack x.ram

theorem workCall (h : WorkFree x y) : GuardCert 5 y (WorkCalling x) := by
  apply GuardCert.atPc h.pc
  journal_rf_work_call [h.sp,h.off]
  apply GuardCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,by decide,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simp
  · simp [bump]
  · intro _
    direct_bounds
  · direct_bounds
  · intro _
    decide
  · simp [h.sp,word64_at]
  · simp [Fill.value,Form.xor_self] <;> rfl
  · simp [h.bp]
  · simp [h.bx]
  · simp [h.dest]
  · simp [h.off]
  · simp
  · simp [h.found]
  · intro j hj hi
    simp (disch := omega) [h.high]
  · simp [workStack,h.mem,h.sp]

end Kernel.Proofs.Direct.Ramfs
