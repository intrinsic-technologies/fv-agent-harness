import Kernel.Proofs.RunNmiUserReady
import Kernel.Proofs.RunServiceRingRule
import Kernel.Proofs.SlotModelTables
import Kernel.Proofs.UserRunAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

structure UserEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (k : Nat) (c d : PlatformState) (o : StepObs) : Prop where
  run : RunEdge w e sig k c d o
  control : RunControl d
  replay : BootPair.ModelReplay w e sig k c
  active : c6iMetalLayout.activeSlotOfCR3 d.cpu.CR3 = some i
  stores : StoreBound i e (raiseSignal (sig k) c)
  frame : Frame (Stable i) c.cpu.external d.cpu.external
  quiet : CpuNicQuiet o
  uart : o.uartWrites = []
  reads : CpuNoMmioReads w e (raiseSignal (sig k) c)
  user : c.cpu.CPL = 3 → Checked w e sig b k c i ∧ RunService.UserBoundary w e sig b k c
  leaveReplay : c.cpu.CPL ≠ 3 → MacLog.Replays e (raiseSignal (sig k) c)

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l : Nat} {b c d z : PlatformState} {i : Fin 16} {o r : StepObs}

theorem Transition.userEdge (step : Transition w e sig b k c i d o)
    (p : Resume.Boundary (RunPrefix I) w e sig b k c)
    (chk : Checked w e sig b k c i) (device : RunService.UserBoundary w e sig b k c) :
    UserEdge w e sig b i k c d o := by
  obtain ⟨t,ret,eq⟩ := step.retirement
  have state : d = (complete e (raiseSignal (sig k) c) t).1 := congrArg Prod.fst eq
  have obs : o = (complete e (raiseSignal (sig k) c) t).2 := congrArg Prod.snd eq
  subst d o
  exact ⟨step.run,step.control,chk.replay,next_active ret.writes chk.source.slot.active,
    ret.stores,ret.full_frame (at_prefix p),
    ⟨ret.ports.1,ret.ports.2,mmio_empty p.boot.1 (bar_prefix p) ret.writes⟩,
    congrArg List.reverse ret.uart,chk.mmio p.boot.1 ret.step,fun _ => ⟨chk,device⟩,
    fun away => (away chk.source.slot.user.cpl).elim⟩

theorem UserEdge.leave (trip : RunNmi.UserRoundTrip i w e sig k c d z o r) :
    UserEdge w e sig b i (k+1) d z r := by
  have ret := trip.trip.restore
  refine ⟨trip.runLeave,trip.resumeControl,trip.modelLeave,trip.post.slot.active,?_,?_,
    ret.quiet,ret.uart,ret.reads,?_,fun _ => trip.leaveReplays⟩
  · intro p v hit
    rw [ret.stores] at hit
    contradiction
  · apply (SlotModel.leavingFrame trip.arrival.stable trip.trip).mono
    intro p hp
    have away := stable_away trip.arrival.world hp
    exact ⟨away.1.2.2,fun hit => away.2
      (nicAsyncDmaMemory_subset_nicMemory trip.arrival.world.1.nicMmioBaseValid hit)⟩
  · intro user
    rw [trip.landing.1] at user
    contradiction

theorem UserEdge.dma (log : UserEdge w e sig b i k c d o) (edge : Edge e sig k c d o)
    (back : FlowCert.DmaBacked c.cpu.external) : FlowCert.DmaBacked d.cpu.external := by
  by_cases user : c.cpu.CPL = 3
  · obtain ⟨t,step,_⟩ := retired_iff.mp edge
    have ret := (log.user user).1.attempt.retired step
    intro q hq
    apply NicBar.servicePresent step edge
    rw [ret.writes.nic q (.inl hq)]
    exact back q hq
  exact RunService.replay_aperture edge (log.leaveReplay user) back

theorem UserEdge.protect (path : Span e sig (UserEdge w e sig b i) k c l z)
    (src : AtUser w sig k i c) :
    c6iMetalLayout.activeSlotOfCR3 z.cpu.CR3 = some i ∧
    Frame (Stable i) c.cpu.external z.cpu.external ∧
    ∀ j, userMappingsConfined z j ∧
      ∀ a b x y, walkUserIndices z.cpu.external (c6iMetalLayout.slotPml4 j) a b x y =
        walkUserIndices c.cpu.external (c6iMetalLayout.slotPml4 j) a b x y := by
  have frame := path.fold (fun _ y => Frame (Stable i) c.cpu.external y.cpu.external)
    (Frame.refl _) (fun _ _ _ _ prior _ step => prior.trans step.frame)
  refine ⟨path.fold (fun _ y => c6iMetalLayout.activeSlotOfCR3 y.cpu.CR3 = some i)
    src.ready.slot.active (fun _ _ _ _ _ _ step => step.active),frame,?_⟩
  intro j
  exact (mappings (c := c) (d := z) frame (src.ready.slot.image.slots j).holds).2

theorem UserEdge.journal (path : Span e sig (UserEdge w e sig b i) k c l z)
    (hb : Booted pin w e b) (pre : Span e sig (RunEdge w e sig) 0 b k c)
    (j : Nat) (lo : k ≤ j) (hi : j < l) :
    StoreBound i e (steppedWith e sig b j) ∧ RunMac.Skip (storesAt e (steppedWith e sig b j)) ∧
    Transport.ioStores KernelLinkMap.pinned pin (traceWith e sig b) j
      (storesAt e (steppedWith e sig b j)) ∧
    ∀ u : Fin 16, u ≠ i → ∀ p v, (p,v) ∈ storesAt e (steppedWith e sig b j) →
      ¬ (c6iMetalLayout.slotRange u).contains p := by
  obtain ⟨cov,actual,_⟩ := pre.traced (b₀ := b) rfl covered_zero
  have step := (path.traced actual cov).2.2 j lo hi
  exact ⟨step.stores,step.stores.mac (w := w) hb.1,step.stores.ioStores (w := w) hb.1 _ _,
    fun _ ne => step.stores.other (w := w) hb.1 ne⟩

end Kernel.Proofs.Direct.UserRun
