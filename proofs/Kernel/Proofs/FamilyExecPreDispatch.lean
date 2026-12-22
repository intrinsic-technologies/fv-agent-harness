import Kernel.Proofs.FamilyExecPreResolveTail

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.ExecPre.ip2019b0
slot_rule ProcessRun.ExecPre.ip2019b3
slot_rule ProcessRun.ExecPre.ip2019b6
slot_rule ProcessRun.ExecPre.ip2019bc
slot_rule ProcessRun.ExecPre.ip2019c7
slot_rule ProcessRun.ExecPre.ip2019d1

end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

structure SavedFrame (rs : Direct.ProcessRun.Regs) (m : Ram) : Prop where
  bxWord : memLoad m 0x123fee8 64 = rs[3]
  r12Word : memLoad m 0x123fef0 64 = rs[12]
  r13Word : memLoad m 0x123fef8 64 = rs[13]
  r14Word : memLoad m 0x123ff00 64 = rs[14]
  r15Word : memLoad m 0x123ff08 64 = rs[15]
  bpWord : memLoad m 0x123ff10 64 = rs[5]
  retWord : memLoad m 0x123ff18 64 = 0x200cae

theorem protectedGlobal {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x210b10 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x211d60) :
    Direct.LoaderBoundary.Avoids SysTransition.History.Protected (Write.store a v).journal := by
  have mac : Separate a (n/8) 0x62a9c6 6 := by unfold Separate; simp; omega
  have flag : Separate a (n/8) 0x62a9d8 4 := by unfold Separate; simp; omega
  refine .store (.store mac flag) ?_ (by omega)
  rintro p hp (((cur|⟨i,role⟩)|table)|(⟨j,fw⟩|fr))
  all_goals (try unfold BootPT.area at *); (try unfold Window at *); omega

theorem jne32 (f : Bool) (v : Addr) : condHolds 5#4 (testSpec f v v) = !(v == 0) := by
  change condHolds 5 (testSpec f v v) = _
  have h := test_z' f v
  rw [show condHolds 5 (testSpec f v v) = !(condHolds 4 (testSpec f v v)) from rfl,h]

def resetArgs (m : Ram) : Ram :=
  memStore (memStore (memStore m 0x210b18 (0 : Addr)) 0x210b10 (0 : BitVec 32))
    0x210b14 (0 : BitVec 32)

structure AtArgv (rs : Direct.ProcessRun.Regs) (m : Ram) (z : View) : Prop where
  pc : z.pc = 0x2019db
  sp : z.regs[4] = 0x123fea0
  bp : z.regs[5] = 0x123ff10
  bx : z.regs[3] = rs[7]
  argv : z.regs[12] = rs[2]
  envp : z.regs[13] = rs[1]
  r14 : z.regs[14] = rs[14]
  r15 : z.regs[15] = 0
  ram : z.ram = resetArgs m

theorem afterResolveOk {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View}
    (h : ResolveFailed rs m 0 z) :
    SysTransition.History.Safe.Proof 6 z (AtArgv rs m) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019b0 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019b3 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019b6 rfl sameMx)
    0x201ace 0x2019bc (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32,h.value] at hz
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019bc rfl sameMx) with [sp]
  · slot_guard [sp]
  · apply protectedGlobal <;> decide
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019c7 rfl sameMx) with
    [sp,SlotModel.Form.legacyStoreImm32,Direct.Form.legacyStoreImm32]
  · slot_guard [sp]
  · apply protectedGlobal <;> decide
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019d1 rfl sameMx) with
    [sp,SlotModel.Form.legacyStoreImm32,Direct.Form.legacyStoreImm32]
  · slot_guard [sp]
  · apply protectedGlobal <;> decide
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sp,h.bp,h.bx,h.argv,h.envp,h.r14,h.value,h.ram,resetArgs]

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
