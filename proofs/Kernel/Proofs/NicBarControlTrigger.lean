import Kernel.Proofs.NicBarControlStep
import Kernel.Proofs.NicBarEventCredit
import Kernel.Proofs.NicBarRxRing

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {m : Ram} {x y : PlatformState} {o : StepObs}
  {e : PlatformEnv} {sig : SignalSchedule} {h k : Nat} {up : Bool}

theorem EventState.credit (start : EventState h up x) (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    {v : UInt32} (events : o.mmioWrites = [⟨Reg.aenqHead,v⟩])
    (mem : Frame ControlMem x.cpu.external m)
    (active : x.nic.dev.resetting = false)
    (groups : x.nic.dev.ctrl.groups ≠ 0 ∨ x.nic.dev.ctrl.disabled = true)
    (value : v.toNat = h+16) :
    ControlStep h up x y o ∧ y.nic.dev.ctrl.credits = h+16 := by
  let s := beginStep x.nic.cfg x.nic.dev m
  let a := setReg s Reg.aenqHead sentinel.toNat
  let t := withCtrl a {x.nic.dev.ctrl with credits := h+16}
  have ok : AcceptHead s.nic h := ⟨active,start.ring.room,start.ring.used,groups⟩
  have ack : a.nic = x.nic.dev := (Service.Shadow.write s (off := Reg.aenqHead) (by decide) sentinel.toNat).1
  have same : persistent t.nic = persistent x.nic.dev := by
    change persistent {a.nic with ctrl := {x.nic.dev.ctrl with credits := h+16}} = _
    rw [ack]
    rfl
  have act : o.mmioWrites.foldl handle s = t := by
    rw [events,List.foldl_cons,List.foldl_nil]
    exact aenq_handle s ok value (start.aenq.keep (mem.mono fun _ => Or.inl))
  have prog : RxPost.Programmed t.nic := by
    apply start.programmed.keep (x := t.nic) rfl
    change a.nic.rx = x.nic.dev.rx
    exact congrArg Ena.Device.rx ack
  exact start.step edge retired t act same rfl rfl rfl
    (Nat.le_trans start.ring.reserved start.ring.room) (Nat.le_refl _)
    (ack_log s (off := Reg.aenqHead) (by decide) sentinel.toNat)
    (mem.trans (control_write s sentinel.toNat (off := Reg.aenqHead) (by unfold OtherWord; decide))) prog

theorem EventState.rx (start : EventState h up x) (edge : Edge e sig k x y o)
    (retired : retiredMemory e (raiseSignal (sig k) x) = some m)
    (events : o.mmioWrites = [⟨Reg.rxSqDb,32⟩]) (mem : Frame ControlMem x.cpu.external m)
    (empty : RxEmpty x.nic.dev) (active : x.nic.dev.resetting = false)
    (rss : x.nic.dev.ctrl.rss = true) (entries : RxEntries m 32) :
    ControlStep h up x y o ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits := by
  let s := beginStep x.nic.cfg x.nic.dev m
  let a := setReg s Reg.rxSqDb sentinel.toNat
  let t := withCtrl (withQueue a false {firstRx with posted := 32})
    {x.nic.dev.ctrl with rxPool := firstPool m}
  have ack : a.nic = x.nic.dev := (Service.Shadow.write s (off := Reg.rxSqDb) (by decide) sentinel.toNat).1
  have same : persistent t.nic = persistent x.nic.dev := by
    change persistent {a.nic with
      rx := some {firstRx with posted := 32}, ctrl := {x.nic.dev.ctrl with rxPool := firstPool m}} = _
    rw [ack]
    rfl
  have act : o.mmioWrites.foldl handle s = t := by
    rw [events,List.foldl_cons,List.foldl_nil]
    exact rx_handle s start.dma empty active rss entries
  exact start.step edge retired t act same rfl rfl rfl start.ring.reserved start.ring.room
    (ack_log s (off := Reg.rxSqDb) (by decide) sentinel.toNat)
    (mem.trans (control_write s sentinel.toNat (off := Reg.rxSqDb) (by unfold OtherWord; decide)))
    (entries.programmed rfl rfl)

end Kernel.Proofs.Direct.NicBar
