import Kernel.Proofs.AssemblyExecLookup
import Kernel.Proofs.FamilyExecPrePerm
import Kernel.Proofs.FamilyExecPreDispatch

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert)

variable {rs : Direct.ProcessRun.Regs} {y : View} {i : Fin 16}

theorem lookupOrdinary {m : Ram} {n : Nat} {u : BitVec 32}
    (key : inoMode m 2 = 0x8100) (ok : FsRun.Resolve.curSearch m n u) : n ≠ 2 := by
  intro eq
  subst n
  unfold FsRun.Resolve.curSearch FsRun.Resolve.searchBits at ok
  rw [key] at ok
  split at ok <;> exact ok (by decide)

open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

theorem lookupRefusal {rs : Direct.ProcessRun.Regs} {m : Ram} {v : Addr} {z : View}
    (h : ResolveFailed rs m v z) (nz : v ≠ 0) (sf : SavedFrame rs m) :
    SysTransition.History.Safe.Proof 3 z (fun out => AtRefusal rs v out ∧ out.ram = m) := by
  have sp := h.sp
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019b0 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019b3 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ExecPre.ip2019b6 rfl sameMx)
    0x201ace 0x2019bc (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse hz =>
    exfalso
    simp [StatusFlags.ofRFLAGS_store,jne32,h.value] at hz
    exact nz hz
  apply AvoidCert.done
  refine ⟨?_,h.ram⟩
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals (try simp [sp,h.value,h.ram])
  all_goals (try rw [h.ram])
  all_goals first
    | exact sf.bxWord | exact sf.r12Word | exact sf.r13Word | exact sf.r14Word
    | exact sf.r15Word | exact sf.bpWord | exact sf.retWord

theorem lookupTail (h : ResolveReturned rs y) (idx : LookupIndex y)
    (nb : y.regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (caller : rs[7] = entryAddr i) (sf : SavedFrame rs y.ram) (key : inoMode y.ram 2 = 0x8100) :
    (∃ cost v, v ≠ KernelObjects.Dispatch.kBlock ∧ SysTransition.History.Safe.Proof cost y
      (fun out => AtRefusal rs v out ∧ out.ram = y.ram)) ∨
    (∃ n, n < 256 ∧ n ≠ 2 ∧ SysTransition.History.Safe.Proof 34 y
      (AtArgv rs (memStore y.ram 0x123fedc (BitVec.ofNat 32 n)))) := by
  have refuse {cost : Nat} {v : Addr} (nz : v ≠ 0) (noBlock : v ≠ KernelObjects.Dispatch.kBlock)
      (proof : SysTransition.History.Safe.Proof cost y (ResolveFailed rs y.ram v)) :
      ∃ t r, r ≠ KernelObjects.Dispatch.kBlock ∧ SysTransition.History.Safe.Proof t y
        (fun out => AtRefusal rs r out ∧ out.ram = y.ram) :=
    ⟨cost+3,v,noBlock,AvoidCert.bind proof fun _ hit => lookupRefusal hit nz sf⟩
  by_cases zero : y.regs[0] = 0
  · rcases idx zero with small | missing
    · let n := (memLoad y.ram 0x123fe7c 32).toNat
      have bound : n < 256 := small
      have ino : memLoad y.ram 0x123fe7c 32 = BitVec.ofNat 32 n := by simp [n]
      by_cases reg : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr n + 16#64) 32) = 0x8000
      · have pre := toPermTest h zero caller bound ino reg
        by_cases ok : FsRun.Resolve.curSearch y.ram n (memLoad y.ram (entryAddr i + 0x2bc) 32)
        · refine .inr ⟨n,bound,lookupOrdinary key ok,?_⟩
          exact AvoidCert.bind (k := 15) pre fun _ hit =>
            AvoidCert.bind (resolveOk h hit ok) fun _ out => afterResolveOk out
        · exact .inl (refuse (v := 0xfffffffffffffff3) (by decide) (by decide)
            (AvoidCert.bind (k := 6) pre fun _ hit => resolveNoExec h hit ok))
      · exact .inl (refuse (v := 0xfffffffffffffff3) (by decide) (by decide)
          (resolveNotReg h zero bound ino reg))
    · exact .inl (refuse (v := 0xfffffffffffffffe) (by decide) (by decide) (resolveNoEnt h zero missing))
  · exact .inl (refuse zero nb (resolveFailed h zero))

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
