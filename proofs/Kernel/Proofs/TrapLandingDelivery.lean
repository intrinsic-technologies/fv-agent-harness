import Kernel.Proofs.TrapLandingFields
import Kernel.Proofs.UserStateRegion

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k j l nr : Nat} {b c d z : PlatformState} {i : Fin 16} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem generated (d : UserFault.Payload) (u : Uart.Bus) :
    MacLog.Generated u (d.stores u) := by
  unfold UserFault.Payload.stores
  generalize d.words = ws
  induction ws generalizing u with
  | nil => exact .refl _
  | cons a ws ih =>
    rw [List.foldl_cons]
    exact (MacLog.Generated.store u a.1 a.2).trans (ih _)

structure Passage (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (c d : PlatformState) (o : StepObs) : Prop where
  inputs : Frame Inputs c.cpu.external d.cpu.external
  slot : Frame (c6iMetalLayout.slotRange 0).contains c.cpu.external d.cpu.external
  root : d.cpu.CR3 = c.cpu.CR3
  priv : d.cpu.CPL = 0
  quiet : Tx.txDoorbellWrites o = []
  replays : MacLog.Replays e (raiseSignal (sig k) c)

omit [Kernel.Proofs.NetworkConfig] in
theorem Passage.tables (h : Passage e sig k c d o) :
    Frame (c6iMetalLayout.slotTables 0).contains c.cpu.external d.cpu.external :=
  h.inputs.mono fun _ hp => Direct.Inputs.tables (UserState.PageReads.slot (s := 0) hp).1

theorem delivery (h : UserRun.DebugEntry w e sig k i c) (db : UserRun.SysDebug i c)
    (pre : Service.Precise w c) :
    let a := raiseSignal (sig k) c
    let d := complete e a (UserFault.debugResult e a)
    Passage e sig k c d.1 d.2 := by
  let a := raiseSignal (sig k) c
  let t := UserFault.debugResult e a
  obtain ⟨ready,_,trap,_,fr⟩ := h.landing
  have hw := ready.world
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram := by
    rw [show a.cpu.external = c.cpu.external from (raised_fields (sig k) c).2.2.2.2.1]
    exact h.retirement.writes.nic
  refine ⟨fr,?_,trap.root.trans db.root.symm,trap.cpl,?_,?_⟩
  · have svc := (Service.precise (e := e) (t := t) hw (pre.raise (sig k)) cpu).1
    have raw : Frame (fun p => ¬ TrapFrameBytes c6iMetalLayout p) a.cpu.external t.external.ram := by
      unfold t UserFault.debugResult
      rw [UserFault.kernel_external]
      exact (UserFault.kernelFrame (input e a)).frame (input e a).external
    rw [show a.cpu.external = c.cpu.external from (raised_fields (sig k) c).2.2.2.2.1] at raw
    refine (raw.mono ?_).trans (svc.mono fun _ hp => (TablesOrSlot.stable (.inr ⟨0,hp⟩) hw).2)
    intro p hp
    have := UserState.slot_high (s := 0) hp
    change ¬ ((0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
      (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000))
    omega
  · have empty := Service.precise_mmio (e := e) (t := t) hw (pre.raise (sig k)) cpu
    change Tx.txDoorbellWrites (complete e a t).2 = []
    unfold Tx.txDoorbellWrites
    rw [empty]
    rfl
  · apply MacLog.Replays.ofGenerated h.retirement.step
    unfold UserFault.debugResult
    rw [UserFault.kernel_external]
    exact generated _ _

theorem Passage.request (path : Span e sig (Passage e sig) k c l z)
    (start : traceWith e sig b k = c)
    (prior : Transport.request KernelLinkMap.pinned pin (traceWith e sig b) j k nr) :
    Transport.request KernelLinkMap.pinned pin (traceWith e sig b) j l nr := by
  refine (path.fold (fun m y => traceWith e sig b m = y ∧
    Transport.request KernelLinkMap.pinned pin (traceWith e sig b) j m nr)
    ⟨start,prior⟩ ?_).2
  rintro m x y o ⟨atX,req⟩ edge h
  subst x
  have atY := (next_trace (b₀ := b) (sig := sig) (k := m) edge).1
  refine ⟨atY,SysTransition.request_next req ?_ ?_ ?_⟩
  · rw [atY]
    exact h.inputs.mono fun _ hp => hp.input
  · rw [atY]
    exact h.root
  · rw [atY]
    exact h.priv

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
