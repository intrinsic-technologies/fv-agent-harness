import Kernel.Proofs.FileExecProtect
import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.ProcessFilesDispatch
import Kernel.Proofs.FamilyExecSlotLookup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.FileExecLookup [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Protected =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Protected,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.LoaderBoundary.protectedConst =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.protectedConst,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.Proof,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.protectedGlobal =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.ExecValidation.protectedGlobal
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.lookupRefusal
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.resolveFailed
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.resolveNoEnt
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.resolveNotReg
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.toPermTest
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.resolveNoExec
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.resolveOk
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed.afterResolveOk

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Direct.ProcessRun (Regs entryAddr)
open Direct.LoaderBoundary (AvoidCert)
open SlotModel.SysTransition.Driver.Framed.ExecValidation (Proof)
open SlotModel.ProcessRun.ExecPre (ResolveReturned LookupIndex SavedFrame ResolveFailed
  AtRefusal AtArgv lookupOrdinary)
open SlotModel.FsRun.Resolve (curSearch)
open Kernel.Proofs.FileExecLookup.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.LookupFramed
open ProcessView.Files (Can Inode)

private theorem executeBit (md owner uid : BitVec 32)
    (ok : (if owner = uid then ((md.setWidth 64 >>> 6).setWidth 32) else md).setWidth 8
        &&& 1 ≠ 0) : PermOk md owner uid 1 := by
  unfold PermOk permBits
  by_cases eq : owner = uid
  · subst owner
    simp only [ite_true] at ok ⊢
    bv_kernel
  · rw [ite_eq_right eq] at ok
    rw [ite_eq_right (Ne.symm eq)]
    bv_kernel

theorem executePermission {m : Ram} {u : Inode} {uid : BitVec 32}
    (ok : curSearch m u.val uid) : Can m u uid.toNat 1 :=
  (permission m u uid 1).mp (executeBit _ _ _ ok)

structure Accepted (i : Fin 16) (y : View) (u : Inode) : Prop where
  ok : y.regs[0] = 0
  index : u.val = (memLoad y.ram 0x123fe7c 32).toNat
  ordinary : u.val ≠ 2
  regular : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr u.val + 16#64) 32) = 0x8000
  permission : Can y.ram u (memLoad y.ram (entryAddr i + 0x2bc) 32).toNat 1

def Refusal (claim : Prop) (rs : Regs) (y : View) : Prop :=
  ∃ (cost : Nat) (v : Addr), (claim → v.msb = true) ∧ v ≠ KernelObjects.Dispatch.kBlock ∧ Proof cost y
    (fun out => AtRefusal rs v out ∧ out.ram = y.ram)

theorem decideLookup {claim : Prop} {rs : Regs} {i : Fin 16} {y : View}
    (h : ResolveReturned rs y) (idx : LookupIndex y)
    (bad : y.regs[0] ≠ 0 → claim → y.regs[0].msb = true)
    (nb : y.regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (caller : rs[7] = entryAddr i) (sf : SavedFrame rs y.ram) (key : inoMode y.ram 2 = 0x8100) :
    Refusal claim rs y ∨ (∃ u : Inode, Accepted i y u ∧ Proof 34 y
      (AtArgv rs (memStore y.ram 0x123fedc (BitVec.ofNat 32 u.val)))) := by
  have fail {cost : Nat} {v : Addr} (nz : v ≠ 0) (neg : claim → v.msb = true)
      (noBlock : v ≠ KernelObjects.Dispatch.kBlock)
      (proof : Proof cost y (ResolveFailed rs y.ram v)) : Refusal claim rs y :=
    ⟨cost+3,v,neg,noBlock,AvoidCert.bind proof fun _ hit => lookupRefusal hit nz sf⟩
  by_cases zero : y.regs[0] = 0
  · rcases idx zero with small | missing
    · let n := (memLoad y.ram 0x123fe7c 32).toNat
      have bound : n < 256 := small
      have ino : memLoad y.ram 0x123fe7c 32 = BitVec.ofNat 32 n := by simp [n]
      by_cases reg : ((0xf000 : BitVec 32) &&& memLoad y.ram (inodeAddr n + 16#64) 32) = 0x8000
      · have pre := toPermTest h zero caller bound ino reg
        by_cases ok : curSearch y.ram n (memLoad y.ram (entryAddr i + 0x2bc) 32)
        · refine .inr ⟨⟨n,bound⟩,⟨zero,rfl,lookupOrdinary key ok,reg,executePermission ok⟩,?_⟩
          exact AvoidCert.bind (k := 15) pre fun _ hit =>
            AvoidCert.bind (resolveOk h hit ok) fun _ out => afterResolveOk out
        · exact .inl (fail (v := 0xfffffffffffffff3) (by decide) (fun _ => by decide) (by decide)
            (AvoidCert.bind (k := 6) pre fun _ hit => resolveNoExec h hit ok))
      · exact .inl (fail (v := 0xfffffffffffffff3) (by decide) (fun _ => by decide) (by decide)
          (resolveNotReg h zero bound ino reg))
    · exact .inl (fail (v := 0xfffffffffffffffe) (by decide) (fun _ => by decide) (by decide)
        (resolveNoEnt h zero missing))
  · exact .inl (fail zero (bad zero) nb (resolveFailed h zero))

end Kernel.Proofs.Direct.ProcessFiles.Exec
