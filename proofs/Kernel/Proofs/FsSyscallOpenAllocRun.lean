import Kernel.Proofs.FsSyscallOpenAlloc
import Kernel.Proofs.FsSyscallCloseClear

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseP ReleaseAll)
open Kernel.Proofs.KernelObjects.FdPipe (firstFree procAddr)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x y z : View} {p : Fin 16}

theorem release_bounds {q : Addr} (h : Direct.NetRun.DenialVisit.Widen ReleaseAll q) :
    q.toNat < 0x62a9e2 := by
  rcases h with (role | ⟨r,_,w⟩) | pass
  · have := Registry.role_below role
    omega
  · have := r.isLt
    unfold BootRow Window at w
    omega
  · have := Direct.NetRun.DenialVisit.PassiveBytes.bounds pass
    omega

theorem release_area (q : Addr) (h : Direct.NetRun.DenialVisit.Widen ReleaseAll q) : ¬ Area q :=
  fun a => by
    have := release_bounds h
    unfold Area Window at a
    omega

theorem widen_kept (q : Addr) (h : Direct.NetRun.DenialVisit.Widen ReleaseAll q) :
    Direct.NetRun.DenialVisit.Widen Registry.PC.Journal.kept q := by
  rcases h with r | pass
  · exact .inl (FsRecovery.Close.ReleaseP.kept r)
  · exact .inr pass

theorem allocFinishA (e : WordCompare.Alloc.Entry p x y) (sp : x.regs[4] = 0x123fed0)
    (h : WordCompare.Alloc.Found y (firstFree x.ram (procAddr p) 0 32) z) {addr : Addr}
    (pop : Site addr (Form.pop 0x5d)) (ret : Site (addr+1) Form.ret) (ip : z.pc = addr)
    (popOk : (addr == 0x202310) = false) (popRx : (addr == 0x205b90) = false)
    (retOk : (addr + 1 == 0x202310) = false) (retRx : (addr + 1 == 0x205b90) = false) :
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

theorem allocRunA (pc : x.pc = 0x203cd0) (sp : x.regs[4] = 0x123fed0)
    (proc : x.regs[14] = Transport.proc KernelLinkMap.pinned p) :
    Direct.NetRun.DenialVisit.LeafCert ReleaseAll
      (10 + (WordCompare.Alloc.cost x.ram p 0 32 + 2)) x (WordCompare.Alloc.Post p x) := by
  refine (allocEntryA (K := Direct.NetRun.DenialVisit.Widen ReleaseAll) release_area pc sp proc).bind ?_
  intro y e
  have loop := (Registry.PC.PhysicalJournal.Checked.SlotModel.WordCompare.Alloc.scan
    (x := y) (p := p) (i := 0) 32 rfl e.pc e.arg e.cx e.ax).mono widen_kept
  have frame := WordCompare.Alloc.unchanged x p (i := 0) 32 (by decide)
  rw [e.ram,frame.1,frame.2] at loop
  refine loop.bind ?_
  intro z h
  rcases h.pc with ip | ip
  · exact allocFinishA e sp h WordCompare.Alloc.ip202158 WordCompare.Alloc.ip202159 ip
      rfl rfl rfl rfl
  · exact allocFinishA e sp h WordCompare.Alloc.ip202153 WordCompare.Alloc.ip202154 ip
      rfl rfl rfl rfl

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
