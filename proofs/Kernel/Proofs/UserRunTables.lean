import Kernel.Proofs.UserRunCheck
import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.SlotModelTrapLive
import Kernel.Proofs.RunColdRetention

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def TableFrame (a c : PlatformState) : Prop := Frame Descriptors.Area a.cpu.external c.cpu.external

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {a b c d : PlatformState} {i : Fin 16} {t : BusCpu} {o r : StepObs}
  {op : Form} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem TableFrame.gdt (h : TableFrame a c)
    (word : WordAt a.cpu.external 0x1200018 0x00cf13000000ffff) :
    WordAt c.cpu.external 0x1200018 0x00cf13000000ffff := by
  apply word.frame (P := Descriptors.Area) h
  intro n hn
  unfold Descriptors.Area
  rw [addr_sum _ _ (by change 0x1200018 + n < 2^64; omega)]
  change 0x1200000 ≤ 0x1200018 + n ∧ 0x1200018 + n < 0x1208000
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem TableFrame.fields (h : TableFrame a c) :
    Frame (DescriptorTables c6iMetalLayout).contains a.cpu.external c.cpu.external :=
  fun p hp => h p ⟨hp.1,Nat.lt_of_lt_of_le hp.2 (by decide)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem TableFrame.trans (h : TableFrame a b) (g : TableFrame b c) : TableFrame a c :=
  Frame.trans h g

omit [Kernel.Proofs.NetworkConfig] in
theorem TableFrame.raise (b : PlatformState) (x : Option AsyncSignal) :
    TableFrame b (raiseSignal x b) := by
  unfold TableFrame
  rw [(raised_fields x b).2.2.2.2.1]
  exact .refl _

omit [Kernel.Proofs.NetworkConfig] in
theorem TableFrame.stable (hw : valid w)
    (f : Frame (Resume.StableByte w) b.cpu.external c.cpu.external) : TableFrame b c :=
  f.mono fun _ hp => ⟨hp.off_nmi,fun dma => hp.off_nic hw
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid dma)⟩

theorem TableFrame.cold (hb : Booted pin w e b) (path : Span e sig (Nmi.Tracked w e sig) 0 b k c) :
    TableFrame b c := by
  apply (RunCold.retained hb path).mono
  intro p hp
  unfold RunMac.LocalStore Workspace
  rw [InterruptFrame.inside]
  unfold Descriptors.Area at hp
  omega

theorem TableFrame.live (h : Live.Witness w e sig ip op k a c o) : TableFrame a c := by
  obtain ⟨t,issue,svc⟩ := h.service
  refine (TableFrame.raise a (sig k)).trans ?_
  refine Frame.trans (issue.frame.mono ?_) ((svc.region h.ready.cpu.world).mono
    fun _ hp => .inr (.inl hp))
  intro p hp
  unfold Descriptors.Area at hp
  unfold Workspace
  omega

theorem Retired.tables (h : Retired w e sig k c i t) (atK : RunSecurity.At I w e sig b k c) :
    TableFrame c (complete e (raiseSignal (sig k) c) t).1 :=
  (h.full_frame atK).mono fun _ hp => .inr (.inl hp)

theorem TableFrame.slot (h : SlotModel.Retirement w e sig k b c o op) : TableFrame b c := by
  obtain ⟨_,issue,svc⟩ := h.bus
  exact (TableFrame.raise b (sig k)).trans (issue.descriptors h.before.world svc)

theorem TableFrame.trap (h : SlotModel.Trap.Retirement w e sig k b c o op) : TableFrame b c := by
  obtain ⟨_,issue,svc⟩ := h.bus
  exact (TableFrame.raise b (sig k)).trans (issue.descriptors h.before.world svc)

omit [Kernel.Proofs.NetworkConfig] in
theorem TableFrame.enter (hw : valid w) (precise : Service.Precise w b)
    (edge : Edge e sig k b d o)
    (step : BusStep e (raiseSignal (sig k) b) (RunNmi.enter (input e (raiseSignal (sig k) b)))) :
    TableFrame b d := by
  let a := raiseSignal (sig k) b
  let t := RunNmi.enter (input e a)
  have cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) a.cpu.external t.external.ram :=
    (RunNmi.enter_frame e a).mono fun _ h hf => InterruptFrame.off_nic hw hf h
  have service := (Service.precise (e := e) (t := t) hw (precise.raise (sig k)) cpu).1
  have eq := (PlatformStepResult.next.inj (edge.symm.trans step.retire)).1
  rw [eq]
  exact (TableFrame.raise b (sig k)).trans (TableFrame.stable hw
    (((RunNmi.enter_frame e a).mono fun _ hp => hp.1).trans (service.mono fun _ hp => hp.2)))

omit [Kernel.Proofs.NetworkConfig] in
theorem TableFrame.leave (hw : valid w) (first : TableFrame b d)
    (trip : Resume.RoundTrip w e sig k b d c o r) : TableFrame d c := by
  have both := TableFrame.stable hw trip.restore.frame
  exact fun p hp => (both p hp).trans (first p hp).symm

theorem TableFrame.kernel (h : SlotModel.KernelChecked w e sig k b c o) :
    TableFrame b c := by
  rcases h with irq | ⟨_,step⟩
  · cases irq with
    | enter p =>
      exact TableFrame.enter p.before.world p.before.precise p.trip.enter
        (RunNmi.uniform_enter p.prepared).1
    | leave p =>
      exact TableFrame.leave p.before.world
        (TableFrame.enter p.before.world p.before.precise p.trip.enter
          (RunNmi.uniform_enter p.prepared).1) p.trip
  · exact TableFrame.slot step

theorem TableFrame.block (path : Span e sig (SlotModel.KernelChecked w e sig) j a k c) :
    TableFrame a c :=
  path.fold (fun _ s => TableFrame a s) (Frame.refl _) fun _ _ _ _ prev _ h =>
    prev.trans (.kernel h)

end Kernel.Proofs.Direct.UserRun
