import Kernel.Proofs.ProcessFilesDispatch
import Kernel.Proofs.FsSyscallOpenQueueDispatch
import Kernel.Proofs.VisitStatPathDenied
import Kernel.Proofs.VisitChmodRoute
import Kernel.Proofs.VisitMkdirFramed

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.SysTransition
open SlotModel.SysTransition.Driver.Framed.FilePC (Proof)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

copy_replay Kernel.Proofs.FileDriver [
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp
] in Kernel.Proofs.Direct.SlotModel.FsRun.OpenQueue.openRefused
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.statRefusesF
     Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.chmodRefused
     Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.dentsRefused
     Kernel.Proofs.Direct.SlotModel.FsRun.VisitMkdir.Framed.mkdirRefused
     Kernel.Proofs.Direct.SlotModel.FsRun.VisitMkdir.Framed.unlinkRefused
     Kernel.Proofs.Direct.SlotModel.FsRun.VisitMkdir.Framed.renameRefused

open Kernel.Proofs.FileDriver.Kernel.Proofs.Direct.SlotModel.FsRun

def CheckedNumber (n : Nat) : Prop := n ∈ [4,8,10,11,12,14,15]

theorem refuse {n : Nat} (num : CheckedNumber n) (rs : Regs) (fl : Addr) (m : Ram)
    (i : Fin 16) (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (cap : memLoad m (fieldAddr i 708) 32 = 0) :
    Proof 4 ⟨handler n,rs,fl,m⟩ (Denied rs m 0xfffffffffffffff3) := by
  simp [CheckedNumber] at num
  rcases num with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpenQueue.openRefused rs fl m i proc sp word cap
  · exact FamilyFiles.VisitStatPath.statRefusesF i rs fl m proc sp word cap
  · exact VisitChmod.chmodRefused rs fl m i proc sp word cap
  · exact FamilyFiles.dentsRefused rs fl m i proc sp word cap
  · exact VisitMkdir.Framed.mkdirRefused rs fl m i proc sp word cap
  · exact VisitMkdir.Framed.unlinkRefused rs fl m i proc sp word cap
  · exact VisitMkdir.Framed.renameRefused rs fl m i proc sp word cap

variable {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}

def Denial (i : Fin 16) (x : View) (z : View) : Prop :=
  ∃ y, Fresh i x y ∧ Rejected y 0x200cae 0xfffffffffffffff3 z

variable [Kernel.Proofs.NetworkConfig]

theorem denied (o : Origin s j i ip x) (num : CheckedNumber (regRax (s j).cpu).toNat)
    (cap : field (s j) i ProcessRun.lm.procFsCapOff = 0) :
    Proof (CopyGuard.Dispatch.freshCost (regRax (s j).cpu).toNat + 4) x (Denial i x) := by
  have small : (regRax (s j).cpu).toNat < 34 := by simp [CheckedNumber] at num; omega
  apply AvoidCert.bind (Driver.Framed.FilePC.dispatch o small)
  rintro u ⟨y,f,hd⟩
  have keep := hd.keep
  have sp : u.regs[4] = 0x123ff18 := (keep 4 (by decide) (by decide)).trans f.spAt
  have word := hd.word
  rw [sp] at word
  have capWord : memLoad u.ram (fieldAddr i 708) 32 = 0 := by
    have fr := (o.guards.trans f.afterPush.guards).mono (Q := RoleBytes) fun _ hp => .inr hp
    rw [hd.mem]
    exact (fr.load (n := 32) (role_inside i (off := 708) (by decide) (by decide))).trans
      ((field_load (s j) i (off := 708) (by decide)).trans (congrArg UInt32.toBitVec cap))
  apply (AvoidCert.atPc hd.pc (refuse num u.regs u.flags u.ram i
    ((keep 7 (by decide) (by decide)).trans f.proc) sp word capWord)).weaken
  intro v d
  have same : KeepsRegs [0,1,2,4,6,8,9] y.regs v.regs := by
    intro t ht ok
    simp at ok
    exact (d.keep t ht (by simp; omega)).trans (keep t ht (by simp; omega))
  refine ⟨y,f,d.pc,d.value,?_,same 5 (by decide) (by decide),same 7 (by decide) (by decide),
    same,d.memory.trans hd.mem⟩
  rw [d.sp,f.spAt]
  rfl

end Kernel.Proofs.Direct.ProcessFiles
