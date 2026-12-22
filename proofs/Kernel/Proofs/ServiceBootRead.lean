import Kernel.Proofs.ServiceBootInputs
import Kernel.Proofs.NicAdminReadControl
import Kernel.Proofs.NicBarReset

namespace Kernel.Proofs.Direct.RunIngress.BootInputsAt
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Service NicAdmin
openEnaInternals

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m : Ram} {e : PlatformEnv} {b c : PlatformState} {o : StepObs}
  {q : Probe} {v : UInt32}

private theorem captured (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m)
    (doors : ∀ ev ∈ o.mmioWrites, ev.offset ≠ Reg.rxSqDb)
    (state : let s := o.mmioWrites.foldl handle (beginStep b.nic.cfg b.nic.dev m)
             (∃ req, s.nic.ctrl = {readRequest := req}) ∧ DmaRun.ReadTarget s) :
    BootInputsAt e b := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp step
  have eq := Option.some.inj (retired.symm.trans bus.ram)
  subst m
  obtain ⟨⟨req,ctrl⟩,addr⟩ := state
  obtain ⟨guards,_⟩ :=
    bootCaptureGuards (cfg := b.nic.cfg) (d := b.nic.dev) (m := t.external.ram)
      (req := req) (e.nicInput b.stepNum) doors ctrl addr
  exact of_bus bus guards

private theorem reset_capture (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m)
    (one : o.mmioWrites = [⟨Reg.devCtl,v⟩])
    (idle : (handle (beginStep b.nic.cfg b.nic.dev m) ⟨Reg.devCtl,v⟩).nic.ctrl = {}) :
    BootInputsAt e b := by
  refine captured step retired ?_ ?_
  · rw [one]
    intro ev mem
    obtain rfl := List.mem_singleton.mp mem
    exact (by decide : Reg.devCtl ≠ Reg.rxSqDb)
  · rw [one,List.foldl_cons,List.foldl_nil]
    exact ⟨⟨none,idle⟩,.inl (by rw [idle])⟩

theorem begin_reset (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (idle : b.nic.dev.ctrl.txPending = [])
    (one : o.mmioWrites = [⟨Reg.devCtl,1⟩]) : BootInputsAt e b := by
  let a := setReg (beginStep b.nic.cfg b.nic.dev m) Reg.devCtl sentinel.toNat
  have same : a.nic = b.nic.dev :=
    (Shadow.write (beginStep b.nic.cfg b.nic.dev m) (off := Reg.devCtl) (by decide) _).1
  apply reset_capture step retired one
  exact congrArg Ena.Device.ctrl (NicBar.reset_regs a (by rw [same,idle])).1

theorem release_reset (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (active : b.nic.dev = { resetting := true })
    (one : o.mmioWrites = [⟨Reg.devCtl,0⟩]) : BootInputsAt e b := by
  let a := setReg (beginStep b.nic.cfg b.nic.dev m) Reg.devCtl sentinel.toNat
  have same : a.nic = b.nic.dev :=
    (Shadow.write (beginStep b.nic.cfg b.nic.dev m) (off := Reg.devCtl) (by decide) _).1
  apply reset_capture step retired one
  exact congrArg Ena.Device.ctrl
    (NicBar.reset_release a (by rw [same,active]) (by rw [same,active])).1

theorem poll (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m)
    (p : q.Poll b.nic.cfg b.nic.dev m) (quiet : o.mmioWrites = []) :
    BootInputsAt e b := by
  refine captured step retired (by simp [quiet]) ?_
  rw [quiet,List.foldl_nil]
  refine ⟨?_,.inr p.address⟩
  change ∃ req, b.nic.dev.ctrl = {readRequest := req}
  rcases p.state with ⟨wait,_⟩ | ⟨done,_⟩
  · exact ⟨some q.word,congrArg Ena.Device.ctrl wait⟩
  · refine ⟨none,?_⟩
    rw [done]
    cases q.phase <;> rfl

theorem issue (step : Kernel.Proofs.Checked.Platform.step e b = .next c o)
    (retired : retiredMemory e b = some m) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (idle : b.nic.dev = q.phase.device) (address : regWord b.nic.cfg m Reg.mmioResp 8 = 0x1600000)
    (mark : q.Marker m) (issued : v.toNat = q.word)
    (one : o.mmioWrites = [⟨Reg.mmioRead,v⟩]) : BootInputsAt e b := by
  refine captured step retired ?_ ?_
  · rw [one]
    intro ev mem
    obtain rfl := List.mem_singleton.mp mem
    exact (by decide : Reg.mmioRead ≠ Reg.rxSqDb)
  · rw [one,List.foldl_cons,List.foldl_nil]
    obtain ⟨p,dev⟩ :=
      q.handle_read (beginStep b.nic.cfg b.nic.dev m) dma idle address mark issued
    exact ⟨⟨some q.word,congrArg Ena.Device.ctrl dev⟩,.inr p.address⟩

end Kernel.Proofs.Direct.RunIngress.BootInputsAt

namespace Kernel.Proofs.Direct.RunIngress
open Kernel.Spec.Platform Kernel.Spec.Execution

theorem BootCheck.phase {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
    {i j : Nat} {b c : PlatformState} {r : NicAdmin.ResetPhase}
    (dev : b.nic.dev = r.device) (path : Span e sig P i b j c)
    (quiet : ∀ {k x y obs}, P k x y obs → obs.mmioWrites = []) :
    Span e sig (BootCheck e sig) i b j c :=
  (BootCheck.passive path (by rw [dev]; cases r <;> rfl) quiet).1

end Kernel.Proofs.Direct.RunIngress
