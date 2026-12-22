import Kernel.Proofs.NicAdminReadService
import Kernel.Proofs.NicBarReset
import Kernel.Proofs.NicBarEventSplit

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {r : ResetPhase} {b c : PlatformState} {e : PlatformEnv} {o : StepObs}

theorem ResetPhase.control (dev : s.nic = r.device) (i : Ena.Input) :
    serviceControl s i = s := by
  have read : s.nic.ctrl.readRequest = none := by rw [dev]; cases r <;> rfl
  have tail : s.nic.ctrl.adminTail = none := by rw [dev]; cases r <;> rfl
  have cold : s.nic.ctrl.aenqConfigured = false := by rw [dev]; cases r <;> rfl
  have empty : s.nic.ctrl.pendingEvents = [] := by rw [dev]; cases r <;> rfl
  have phases : NicBar.adminPhase (NicBar.readPhase s i) i = s := by
    simp only [NicBar.readPhase,NicBar.adminPhase,read,tail]
  rw [NicBar.control_split,phases,NicBar.eventSuffix,NicBar.offerEvent_disabled s i (.inr cold)]
  simp only [NicBar.sendEvent,empty]

theorem ResetPhase.after_handle (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m)
    (safe : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb)
    (dev : (o.mmioWrites.foldl handle (beginStep b.nic.cfg b.nic.dev m)).nic = r.device) :
    c.nic.dev = r.device ∧
    Frame responseArea (o.mmioWrites.foldl handle (beginStep b.nic.cfg b.nic.dev m)).ram
      c.cpu.external ∧
    (b.nic.dev.tx = none ∧ b.nic.dev.rx = none → RunMac.Silent b c o) ∧
    Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external := by
  have out := after_control step retired safe
  dsimp only at out
  rw [ResetPhase.control dev] at out
  obtain ⟨eq,rest⟩ := out (dev.symm ▸ r.quiet)
  exact ⟨eq.trans dev,rest⟩

theorem ResetPhase.idle_step (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (dev : b.nic.dev = r.device)
    (quiet : o.mmioWrites = []) :
    c.nic.dev = r.device ∧ Frame responseArea m c.cpu.external ∧
    RunMac.Silent b c o ∧ Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external := by
  have out := ResetPhase.after_handle (r := r) step retired (by simp [quiet])
    (by rw [quiet]; exact dev)
  rw [quiet,List.foldl_nil] at out
  have before : NoTraffic b.nic.dev := dev.symm ▸ r.quiet
  exact ⟨out.1,out.2.1,out.2.2.1 ⟨before.tx,before.rx⟩,out.2.2.2⟩

private theorem safe_reset {v : UInt32} (one : o.mmioWrites = [⟨Reg.devCtl,v⟩]) :
    ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.txSqDb ∧ ev.offset ≠ Reg.rxSqDb := by
  rw [one]
  intro ev h
  obtain rfl := List.mem_singleton.mp h
  change Reg.devCtl ≠ Reg.txSqDb ∧ Reg.devCtl ≠ Reg.rxSqDb
  decide

theorem begin_reset (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (idle : b.nic.dev.ctrl.txPending = [])
    (one : o.mmioWrites = [⟨Reg.devCtl,1⟩]) :
    c.nic.dev = { resetting := true } ∧
    Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external ∧
    (b.nic.dev.tx = none ∧ b.nic.dev.rx = none → RunMac.Silent b c o) := by
  let a := setReg (beginStep b.nic.cfg b.nic.dev m) Reg.devCtl sentinel.toNat
  have same : a.nic = b.nic.dev :=
    (Shadow.write (beginStep b.nic.cfg b.nic.dev m) (off := Reg.devCtl) (by decide) _).1
  have out := ResetPhase.after_handle (r := .resetting) step retired (safe_reset one) (by
    rw [one,List.foldl_cons,List.foldl_nil]
    exact (NicBar.reset_regs a (by rw [same,idle])).1)
  exact ⟨out.1,out.2.2.2,out.2.2.1⟩

theorem release_reset (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (active : b.nic.dev = { resetting := true })
    (one : o.mmioWrites = [⟨Reg.devCtl,0⟩]) :
    DmaCold.Ready c ∧ regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 =
      regWord b.nic.cfg m Reg.mmioResp 8 ∧ RunMac.Silent b c o := by
  let a := setReg (beginStep b.nic.cfg b.nic.dev m) Reg.devCtl sentinel.toNat
  have same : a.nic = b.nic.dev :=
    (Shadow.write (beginStep b.nic.cfg b.nic.dev m) (off := Reg.devCtl) (by decide) _).1
  have released := NicBar.reset_release a (by rw [same,active]) (by rw [same,active])
  obtain ⟨dev,fr,silent,armed⟩ :=
    ResetPhase.after_handle (r := .released) step retired (safe_reset one) (by
      rw [one,List.foldl_cons,List.foldl_nil]
      exact released.1)
  have cfgEq : c.nic.cfg = b.nic.cfg := by
    obtain ⟨_,_,rfl,_⟩ := retired_iff.mp step
    rfl
  refine ⟨⟨dev,armed⟩,?_,silent (by rw [active]; exact ⟨rfl,rfl⟩)⟩
  rw [one,List.foldl_cons,List.foldl_nil] at fr
  change Frame responseArea (reset a 0).ram c.cpu.external at fr
  have first : Frame responseArea m a.ram :=
    response_setReg (beginStep b.nic.cfg b.nic.dev m) (off := Reg.devCtl) (by decide) _
  rw [cfgEq,response_ptr_frame b.nic.cfg (fr.mono fun _ hp => .inr hp),released.2.2]
  exact response_ptr_frame b.nic.cfg (first.mono fun _ hp => .inr hp)

end Kernel.Proofs.Direct.NicAdmin
