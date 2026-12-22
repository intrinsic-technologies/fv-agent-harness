import Kernel.Proofs.SysTransitionRetryResult
import Kernel.Proofs.AssemblyPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {u : Option (Fin 16)} {ret : Addr} {idle flag : Bool}
  {first n k j : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem retrySp_cases (idle : Bool) :
    Schedule.retrySp idle = 0x123fec8 ∨ Schedule.retrySp idle = 0x123fea8 := by
  cases idle <;> simp [Schedule.retrySp]

theorem ParkHandler.readEntry
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (nr : procWord (Schedule.roundSlot first n) x.cpu.external 14 = 0) :
    HighCert.Ready w e a ∧ SysRead.Caller (Schedule.retrySp idle - 56) 0x20858a (view a) ∧
      SysRead.Stack (Schedule.retrySp idle - 56) ∧
      SysRead.Resident a.cpu.external (Schedule.roundSlot first n) ∧
      SysRead.Files w a.cpu.external ∧
      (view a).regs[7] = Transport.proc KernelLinkMap.pinned (Schedule.roundSlot first n) := by
  have r := h.facts.resources
  have st := retrySp_cases idle
  have pc : (view a).pc = 0x202520 := by
    have p := h.atHandler.pc
    rw [show procWord (Schedule.roundSlot first n) (view x).ram 14 = 0 from nr] at p
    exact p
  exact ⟨HighCert.Ready.ofImage h.facts.ready h.facts.image r.dma,
    SysRead.retry_entry st pc h.atHandler.spAt h.atHandler.ret,SysRead.retry_stack st,
    ⟨r.io.data,h.facts.image.slots _,r.io.slots _,h.facts.ready.present⟩,
    ⟨r.tables.boot,r.io.pool,r.tables.files,r.tables.balanced,r.tables.ends⟩,h.atHandler.proc⟩

theorem ParkHandler.serviceRoot
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x j a)
    (zero : Schedule.roundSlot first n = 0) :
    ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0 := by
  intro v act
  rw [h.facts.cr3,Kernel.Proofs.Direct.Schedule.active_root] at act
  have sw := h.entry.switched
  cases flag with
  | true =>
    simp at act
    exact act.symm
  | false =>
    simp at act
    have cur : Schedule.current x.cpu.external = 0 := by
      apply Decidable.of_not_not
      intro nz
      rw [(Schedule.switchRetry.eq).mpr ⟨zero,nz⟩] at sw
      exact Bool.noConfusion sw
    have eq := h.entry.facts.root.cur.symm.trans cur
    rw [act] at eq
    exact (by decide +kernel : ∀ j : Fin 16, slotWord (some j) = 0 → j = 0) v eq

omit [Kernel.Proofs.NetworkConfig] in
theorem readReturning {i : Fin 16} {sp : Addr} {x y : View}
    (st : sp = 0x123fec8 ∨ sp = 0x123fea8) (out : SysRead.Post i (sp-56) 0x20858a x y) :
    Returning sp (fun q => Inputs q ∧ SysRead.untouched (sp-56) q) x y := by
  have retried := out.retry st
  exact ⟨retried.pc,retried.spAt,fun r hr saved => retried.keep r hr saved,retried.stack,
    out.untouched.mono fun _ hp => hp.2,
    untouched_low (currentSlot.mono fun _ hp => hp.input) (by decide) st,
    fun u => untouched_low (rootAddr.input u) (rootAddr.bounds u).2 st⟩

theorem readRetryReturn {i : Fin 16} {sp : Addr} {c : PlatformState}
    (st : sp = 0x123fec8 ∨ sp = 0x123fea8) (back : UserRun.TrapBacked a.cpu.external)
    (res : HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i (sp-56) 0x20858a (view a)) c) :
    FaultDispatch.RetryReturn w e sp a c :=
  retryReturnOfResult st back (fun _ hp => hp.1) res fun _ out => readReturning st out

end Kernel.Proofs.Direct.SlotModel.SysTransition
