import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.DmaRunDoors
import Kernel.Proofs.DmaRunPending
import Kernel.Proofs.DmaRunKernelReady
import Kernel.Proofs.EgressRunCqHistory
import Kernel.Proofs.DmaRunBoot

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {k : Nat} {t : BusCpu} {s : TraceStates} {o : TraceEvents} {z : Ena.Device}

theorem EventHistory.kernel (h : EventHistory s o k) (_priv : (s k).cpu.CPL = 0)
    (bridge : EventHeld (s k).nic.dev z)
    (run : Runtime z (s (k+1)).nic.dev) : EventHistory s o (k+1) := by
  intro live
  have suffix := bridge.suffix.trans run.event
  obtain ⟨disabled,paid⟩ := h (suffix.live live)
  exact ⟨run.disabled.trans (bridge.disabled.trans disabled),
    suffix.budget paid (run.credits.trans bridge.credits)⟩

variable [Kernel.Proofs.NetworkConfig]

theorem runtime_at (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (read : z.ctrl.readRequest = none) (groups : z.ctrl.groups = 0)
    (pending : TeardownPending (captureStep (traceWith e sig b k).nic.cfg
      (traceWith e sig b k).nic.dev t.external.ram))
    (door : Doors (traceWith e sig b k).nic.cfg (traceWith e sig b k).nic.dev t.external.ram z) :
    Runtime z (traceWith e sig b (k+1)).nic.dev := by
  let a := steppedWith e sig b k
  have eq : a.nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  have atCpu : Doors a.nic.cfg a.nic.dev t.external.ram z := by rw [eq]; exact door
  rw [(next_trace (b₀ := b) (sig := sig) (k := k) step.retire).1]
  exact runtime (e.nicInput a.stepNum) (e.rxFrames a.stepNum) (config hb sig k).1
    read groups (by rw [eq]; exact pending) atCpu

theorem History.clear (h : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (events : ∀ x ∈ (obsWith e sig b k).mmioWrites, Door x)
    (pending : TeardownPending (captureStep (traceWith e sig b k).nic.cfg
      (traceWith e sig b k).nic.dev t.external.ram))
    (targets : let a := steppedWith e sig b k
               ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum))
    (head : 11 ≤ (traceWith e sig b k).nic.dev.adminHead)
    (tail : Nat) (live : (traceWith e sig b (k+1)).nic.dev.ctrl.adminTail = some tail)
    (cmd : DestroyCommand) :
    ∀ x ∈ (obsWith e sig b k).deviceJournal, ¬ Dma.within x (enaAcqBase + 64 * cmd.index) 64 := by
  have edge := next_actual (b₀ := b) (sig := sig) (k := k) ⟨_,_,step.retire⟩
  have eq : (steppedWith e sig b k).nic = (traceWith e sig b k).nic := (raised_fields _ _).1
  exact pending_clear edge (config hb sig k).1 (by rw [eq,h.read]) (by rw [eq,h.groups])
    (by rw [eq]; exact head) events live cmd step.ram (by rw [eq]; exact pending) targets

theorem History.finish (h : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (head : 11 ≤ (traceWith e sig b k).nic.dev.adminHead)
    (events : ∀ x ∈ (obsWith e sig b k).mmioWrites, Door x)
    (pending : TeardownPending (captureStep (traceWith e sig b k).nic.cfg
      (traceWith e sig b k).nic.dev t.external.ram))
    (bridge : EventHeld (traceWith e sig b k).nic.dev z)
    (run : Runtime z (traceWith e sig b (k+1)).nic.dev)
    (admin : AdminHistory (traceWith e sig b) (obsWith e sig b) (k+1)) :
    History (traceWith e sig b) (obsWith e sig b) (k+1) := by
  have past : EgressRun.CqHistory (traceWith e sig b) (obsWith e sig b) k := ⟨h.tx⟩
  exact ⟨run.prog.read,run.groups,h.event.kernel priv bridge run,admin,
    (past.runtime hb step h.read h.groups head events pending).prior⟩

def Protect (a : PlatformState) (m : Ram) : Prop :=
  ∀ tail, a.nic.dev.ctrl.adminTail = some tail →
    Frame InputByte a.cpu.external m ∧
    (Tx.nicOffline KernelLinkMap.pinned a → ramReadU32 m KernelLinkMap.pinned.nicOnlineFlag = 0)

theorem History.kernel (h : History (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (step : BusStep e (steppedWith e sig b k) t)
    (priv : (traceWith e sig b k).cpu.CPL = 0)
    (head : 11 ≤ (traceWith e sig b k).nic.dev.adminHead)
    (events : ∀ x ∈ (obsWith e sig b k).mmioWrites, DataDoor x)
    (cpu : Protect (traceWith e sig b k) t.external.ram)
    (ready : KernelReady e (traceWith e sig b k) t.external.ram) :
    History (traceWith e sig b) (obsWith e sig b) (k+1) ∧
    (traceWith e sig b k).nic.dev.adminHead ≤ (traceWith e sig b (k+1)).nic.dev.adminHead := by
  have all : ∀ x ∈ (obsWith e sig b k).mmioWrites, Door x := by
    intro x hx
    exact (events x hx).imp (fun eq => eq) Or.inl
  have triggers := events
  rw [events_at step] at triggers
  let x := traceWith e sig b k
  have dma : x.nic.cfg.dma = c6iMetalLayout.nicDma := by
    unfold x
    rw [RunIngress.trace_cfg]
    exact (entry hb).dma
  have wait : Waiting x.nic.cfg x.nic.dev x.cpu.external := by
    intro tail live
    obtain ⟨cmd,_,_,atHead,door,owed⟩ := h.admin.origin tail live
    exact ⟨cmd,atHead,Option.some.inj (live.symm.trans door),owed⟩
  have pending : TeardownPending (captureStep x.nic.cfg x.nic.dev t.external.ram) := by
    apply wait.data dma triggers
    intro busy
    obtain ⟨reg,tx,_⟩ := ready busy
    cases he : x.nic.dev.ctrl.adminTail with
    | none => exact (busy he).elim
    | some v => exact ⟨(cpu v he).1,reg,tx⟩
  have run := runtime_at hb step h.read h.groups pending (.data _ triggers)
  refine ⟨h.finish hb step priv head all pending (.refl _) run ?_,run.head⟩
  intro tail live
  have eq := congrArg (fun x => x.ctrl.adminTail) (run.prog.pending tail live)
  obtain ⟨inputs,down⟩ := cpu tail (eq.symm.trans live)
  have busy : x.nic.dev.ctrl.adminTail ≠ none := by
    have old : x.nic.dev.ctrl.adminTail = some tail := eq.symm.trans live
    simp [old]
  let a := steppedWith e sig b k
  have targets : ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum) := by
    rw [show a.nic = x.nic from (raised_fields _ _).1,
      show a.stepNum = x.stepNum from (raised_fields _ _).2.2.1]
    exact (ready busy).2.2
  refine h.admin.next dma ?_ (inputs.trans (inputs_after hb step targets)) run.prog ?_ ?_
    (h.clear hb step all pending targets) tail live
  · rw [RunIngress.trace_cfg,RunIngress.trace_cfg]
  · intro offline
    unfold Tx.nicOffline
    rw [(next_trace (b₀ := b) (sig := sig) (k := k) step.retire).1]
    exact (online_flag (config hb sig k).1 e t).trans (down offline)
  · intro _ _ user
    rw [priv] at user
    contradiction

end Kernel.Proofs.Direct.DmaRun
