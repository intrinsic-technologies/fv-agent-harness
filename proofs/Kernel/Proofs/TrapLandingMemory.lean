import Kernel.Proofs.TrapLandingSyscall
import Kernel.Proofs.UserRunTables
import Kernel.Proofs.SysTransitionObserved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k j : Nat} {a b c d z : PlatformState} {i : Fin 16} {v : Int}
variable {p : Addr} {o r : StepObs} {n : Bool}

def TablesOrSlot (p : Addr) : Prop :=
  Descriptors.Area p ∨ ∃ i : Fin 16, (c6iMetalLayout.slotRange i).contains p

omit [Kernel.Proofs.NetworkConfig] in
theorem TablesOrSlot.stable (hp : TablesOrSlot p) (hw : valid w) : Resume.StableByte w p := by
  rcases hp with desc | ⟨i,slot⟩
  · exact ⟨desc.off_nmi,fun hf => desc.off_nic hw
      (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hf)⟩
  refine ⟨?_,fun hf => RunSecurity.nic_outside_slot hw
    (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hf) i slot⟩
  rw [InterruptFrame.inside]
  have := UserState.slot_high (s := i) slot
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem TablesOrSlot.outside (hp : TablesOrSlot p) : ¬ Trap.Workspace p := by
  rcases hp with desc | ⟨i,slot⟩
  · exact Trap.Workspace.descriptors desc
  have := UserState.slot_high (s := i) slot
  intro hit
  have low := (Trap.Support.workspace hit).low
  omega

private theorem entering (h : Trap.Pause n w e sig k a b c o r) :
    Frame TablesOrSlot a.cpu.external b.cpu.external := by
  intro p hp
  have stay := hp.stable h.before.world
  have cpu := RunNmi.enter_frame e (raiseSignal (sig k) a) p stay.1
  rw [(raised_fields (sig k) a).2.2.2.2.1] at cpu
  exact (h.enter.frame p stay.2).trans cpu

theorem trap_memory (h : Trap.Checked w e sig k b c o) :
    Frame TablesOrSlot b.cpu.external c.cpu.external := by
  rcases h with irq | ⟨_,ret⟩
  · cases irq with
    | enter q => exact entering q
    | leave q =>
      intro p hp
      exact (q.trip.restore.frame p (hp.stable q.before.world)).trans (entering q p hp).symm
  obtain ⟨_,issue,svc⟩ := ret.bus
  have cpu := issue.frame
  rw [(raised_fields (sig k) b).2.2.2.2.1] at cpu
  exact (cpu.mono fun _ hp => hp.outside).trans
    (svc.frame.mono fun _ hp => (hp.stable ret.before.world).2)

theorem UserStep.memory (h : UserStep w e sig k b c o) :
    Frame TablesOrSlot b.cpu.external c.cpu.external := by
  rcases h with q | ⟨_,_,q⟩
  · exact trap_memory q
  · exact trap_memory (b := normalized b) q

theorem Debug.Step.memory (h : Debug.Step w e sig k b c o) :
    Frame TablesOrSlot b.cpu.external c.cpu.external := by
  rcases h with q | ⟨_,_,s⟩
  · exact trap_memory q
  rw [← (raised_fields (sig k) b).2.2.2.2.1]
  exact s.svc.frame.mono fun _ hp => (hp.stable s.before.world).2

theorem UserStep.descriptors (h : UserStep w e sig k b c o) : UserRun.TableFrame b c :=
  h.memory.mono fun _ hp => .inl hp

theorem Debug.Step.descriptors (h : Debug.Step w e sig k b c o) : UserRun.TableFrame b c :=
  h.memory.mono fun _ hp => .inl hp

theorem memory_of_frame (h : Frame TablesOrSlot b.cpu.external c.cpu.external)
    (mem : UserRun.UserMemory b.cpu.external) (ready : Ready w e c)
    (back : UserRun.TrapBacked c.cpu.external) (holes : UserAccess.Holes c.cpu.external) :
    UserRun.UserMemory c.cpu.external := by
  have desc : UserRun.TableFrame b c := h.mono fun _ hp => .inl hp
  exact ⟨holes,mem.installed.frame desc.fields,back,ready.backed,
    fun s => (mem.slots s).frame (h.mono fun _ hp => .inr ⟨s,hp⟩)⟩

theorem Debug.AtLstar.memory (h : Debug.AtLstar w e i c d z)
    (path : Span e sig (Debug.Step w e sig) k d j z) (mem : UserRun.UserMemory d.cpu.external) :
    UserRun.UserMemory z.cpu.external := by
  refine memory_of_frame (b := d) ?_ mem h.ready h.back h.holes
  exact path.fold (fun _ x => Frame TablesOrSlot d.cpu.external x.cpu.external)
    (.refl _) fun _ _ _ _ f _ step => f.trans step.memory

theorem Debug.AtLstar.origin {s : TraceStates} {ip : Addr}
    (h : Debug.AtLstar w e i c d z) (origin : SysTransition.Origin s k i ip (view c)) :
    SysTransition.Origin s k i ip (view z) :=
  origin.resume h.pc h.regs (h.intact.mono fun _ hp => hp.input)

end Kernel.Proofs.Direct.SlotModel.TrapLanding
