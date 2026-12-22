import Kernel.Proofs.UserCopyFsCalls
import Kernel.Proofs.UserCopyFsPaths

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.CopyGuard (OtherCert markOther)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
open Kernel.Proofs.KernelObjects.FdPipe (firstFree procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x y z : View} {p : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem allocFinishU (e : WordCompare.Alloc.Entry p x y) (sp : x.regs[4] = 0x123fed0)
    (h : WordCompare.Alloc.Found y (firstFree x.ram (procAddr p) 0 32) z) {addr : Addr}
    (pop : Site addr (Form.pop 0x5d)) (ret : Site (addr+1) Form.ret) (ip : z.pc = addr)
    (popOk : (addr == 0x202310) = false) (popRx : (addr == 0x205b90 || addr == 0x208280 ||
      addr == 0x205970 || addr == 0x205db0) = false)
    (retOk : (addr + 1 == 0x202310) = false) (retRx : (addr + 1 == 0x205b90 || addr + 1 == 0x208280 ||
      addr + 1 == 0x205970 || addr + 1 == 0x205db0) = false) :
    OtherCert K 2 z (WordCompare.Alloc.Post p x) := by
  have rsp : z.regs[4] = 0x123fec0 := (h.regs 4 (by decide) (by decide)).trans e.sp
  have ram := h.ram.trans e.ram
  apply AvoidCert.atPc ip
  slot_avoid_step (markOther _ _ pop popOk unchanged popRx) with [rsp]
  · slot_guard []
  refine AvoidCert.retTo (markOther _ _ ret retOk unchanged retRx) 0x203cda (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · direct_readback [ram,WordCompare.Alloc.saved]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,ram⟩
  · simp [h.ax]
  · simp
  · intro j hj free
    by_cases a : j = 4
    · subst j; simp [sp]
    by_cases b : j = 5
    · subst j; direct_readback [ram,WordCompare.Alloc.saved]
    have keep : j ∉ [0,1,4,5,6,7] := by simp at free; simp [free,a,b]
    have kz : j ∉ [0,1] := by simp at free; simp [free]
    simpa [Ne.symm a,Ne.symm b] using (h.regs j hj kz).trans (e.regs j hj keep)

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_other_replay Kernel.Proofs.CopyTrack [
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.CopyGuard.PhysicalJournal.Cert
] in
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.WordCompare.Alloc.scan
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.fileKind
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.exhausted
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.search
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Ofile.leave
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Mode.prepare
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Mode.follow
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Route.exhausted
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.Route.run
  Kernel.Proofs.Registry.PC.ReapJournal.Checked.SlotModel.FsRun.Open.Rollback.run

fs_handler [
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.CopyGuard.PhysicalJournal.Cert,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.allocFinishA => Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.allocFinishU,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenCall.resolveS => Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenCall.resolveU
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.openBodyQ
