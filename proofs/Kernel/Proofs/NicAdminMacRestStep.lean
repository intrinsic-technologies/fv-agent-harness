import Kernel.Proofs.HighCopyQuietTick
import Kernel.Proofs.NicAdminMacUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs} {i : Fin 16} {t : BusCpu}

structure AdoptedStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  cpu : MacLog.Replays e (raiseSignal (sig k) x)
  protect : MacLog.Protected (storesAt e (raiseSignal (sig k) x))
  untouched : MacLog.Untouched (storesAt e (raiseSignal (sig k) x))
  complete : MacLog.At w e sig b k → traceWith e sig b k = x →
    MacLog.Complete w (MacLog.stores e sig b) k

def RestTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  Assembly.Slice.QuietStep e sig k x y o ∨ AdoptedStep w e sig b k x

theorem RestTick.quiet (cpu : RunMac.BeforeStore e (raiseSignal (sig k) x))
    (none : o.mmioWrites = []) : RestTick w e sig b k x y o := .inl ⟨cpu,none⟩

theorem RestTick.adopted (step : AdoptedStep w e sig b k x) : RestTick w e sig b k x y o :=
  .inr step

theorem RestTick.ordinary (step : SlotModel.KernelChecked w e sig k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    RestTick w e sig b k x y o :=
  .inl (NicAdmin.Mac.ordinary step safe)

theorem RestTick.ofQuietTick (h : Assembly.Slice.QuietTick w e sig b k x y o) :
    RestTick w e sig b k x y o :=
  .inl h.2

theorem RestTick.replays (h : RestTick w e sig b k x y o) :
    MacLog.Replays e (raiseSignal (sig k) x) :=
  h.elim (fun q => q.1.cpu) (fun a => a.cpu)

theorem AdoptedStep.ofBefore (cpu : RunMac.BeforeStore e (raiseSignal (sig k) x))
    (complete : MacLog.At w e sig b k → traceWith e sig b k = x →
      MacLog.Complete w (MacLog.stores e sig b) k) :
    AdoptedStep w e sig b k x :=
  ⟨cpu.cpu,cpu.protect,cpu.skip.bytes,complete⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem bar_next (step : MacLog.Success e sig b k) :
    Kernel.Proofs.Checked.Ena.barEvents (traceWith e sig b (k+1)).nic.cfg
      (traceWith e sig b (k+1)).cpu.external = [] := by
  obtain ⟨u,_,eq,_⟩ := retired_iff.mp step
  rw [eq]
  exact (Direct.Service.rearmed e _ u).events

theorem bar_zero (hb : Booted pin w e b) :
    Kernel.Proofs.Checked.Ena.barEvents (traceWith e sig b 0).nic.cfg
      (traceWith e sig b 0).cpu.external = [] :=
  Direct.Service.no_events (Direct.Service.boot hb).image

structure Carry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) : Prop where
  mode : Continuing w e sig b k
  hist : MacLog.At w e sig b k
  bar : Kernel.Proofs.Checked.Ena.barEvents (traceWith e sig b k).nic.cfg
    (traceWith e sig b k).cpu.external = []

theorem Carry.tick (now : Carry w e sig b k) (hw : valid w)
    (tick : RestTick w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    MacLog.Checks w e sig b k ∧ Carry w e sig b (k+1) := by
  rcases tick with ⟨cpu,none⟩ | step
  · obtain ⟨checks,next⟩ := now.mode.kernel hw now.hist cpu none
    exact ⟨checks,⟨next,checks.advance hw now.hist,bar_next checks.success⟩⟩
  · have all := step.complete now.hist rfl
    have write : MacLog.Action w (traceWith e sig b) (MacLog.stores e sig b) k :=
      .empty step.untouched
    have checks : MacLog.Checks w e sig b k :=
      .empty step.cpu step.protect step.untouched (.complete all)
    exact ⟨checks,⟨.inl fun j => write.keep (all j),checks.advance hw now.hist,
      bar_next checks.success⟩⟩

theorem Carry.user (now : Carry w e sig b k) (hw : valid w)
    (ret : UserRun.Retired w e sig k (traceWith e sig b k) i t) :
    Record w e sig b k ∧ Carry w e sig b (k+1) := by
  obtain ⟨record,next⟩ := now.mode.user hw now.hist ret now.bar
  have step : MacLog.Success e sig b k := next_actual ⟨_,_,ret.step.retire⟩
  exact ⟨record,⟨next,record.after,bar_next step⟩⟩

end Kernel.Proofs.Direct.NicAdmin.Mac
