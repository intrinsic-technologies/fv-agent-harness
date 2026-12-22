import Kernel.Proofs.NicBarSlotLive
import Kernel.Proofs.SlotModelPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {o : StepObs} {pc next : Addr}
  {r : BitVec 5} {off : Nat} {src : BitVec 3}

structure SlotRetirement (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (off : Nat) (src : BitVec 3) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  before : SlotReady w e b
  clear : ¬ Resume.Pending (raiseSignal (sig i) b)
  site : ∃ pc r, SlotSite pc next r off src ∧ b.cpu.RIP = pc ∧ (view b).reg r = ptr off
  bus : ∃ t, Issued w e (raiseSignal (sig i) b) t next off (.reg src) ∧
    c = (complete e (raiseSignal (sig i) b) t).1 ∧ o = (complete e (raiseSignal (sig i) b) t).2

def SlotChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => SlotModel.Interruption w e sig i b c o ∨
    ∃ next off src, SlotRetirement w e sig next off src i b c o

structure SlotResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (off : Nat) (src : BitVec 3) (i : Nat) (b : PlatformState) (j : Nat)
    (c : PlatformState) : Prop where
  ready : SlotReady w e c
  kept : SlotModel.Kept b c
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  last : ∃ k a o, j = k+1 ∧ Span e sig (SlotModel.Interruption w e sig) i b k a ∧
    Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
    Edge e sig k a c o ∧ SlotRetirement w e sig next off src k a c o

namespace SlotRetirement
variable (h : SlotRetirement w e sig next off src i b c o)
include h

theorem frame : Frame (fun p => ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) b.cpu.external c.cpu.external := by
  obtain ⟨t,issue,rfl,_⟩ := h.bus
  rw [← (raised_fields (sig i) b).2.2.2.2.1]
  exact issue.frameSlot (h.before.live.raise _)

theorem ram : retiredMemory e (raiseSignal (sig i) b) =
    some (store b.cpu.external off ((Source.reg src).value (view b))) := by
  obtain ⟨t,issue,_⟩ := h.bus
  rw [issue.step.ram,issue.ram,view_raise,(raised_fields (sig i) b).2.2.2.2.1]

theorem stores : storesAt e (raiseSignal (sig i) b) =
    BusMemory.entries (ptr off) ((Source.reg src).value (view b)) := by
  obtain ⟨t,issue,_⟩ := h.bus
  rw [issue.stores,view_raise]

theorem events : o.mmioWrites =
    barEvents b.nic.cfg (store b.cpu.external off ((Source.reg src).value (view b))) := by
  obtain ⟨t,issue,_,rfl⟩ := h.bus
  change barEvents (raiseSignal (sig i) b).nic.cfg t.external.ram = _
  rw [issue.ram,view_raise,(raised_fields (sig i) b).2.2.2.2.1,(raised_fields (sig i) b).1]

theorem trigger (hit : off ∈ triggers) :
    o.mmioWrites = if ((Source.reg src).value (view b)).toNat.toUInt32 = sentinel then []
      else [⟨off,((Source.reg src).value (view b)).toNat.toUInt32⟩] :=
  h.events.trans (events_store h.before.live.precise.ready.events hit _)

theorem run (owner : ∀ u : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some u → u.val = 0) :
    RunEdge w e sig i b c o := by
  have fr := h.frame.mono (fixed_disjoint h.before.live.world)
  obtain ⟨t,issue,rfl,rfl⟩ := h.bus
  refine ⟨fun _ => issue.safeSlot (h.before.live.raise _),fr,issue.raw.port.empty,
    fun u eq ne => (ne (owner u eq)).elim,?_,?_⟩
  · intro del
    exact Bool.noConfusion ((issue.readySlot (h.before.raise _)).live.free.symm.trans del.2)
  · intro y same _ _
    obtain ⟨z,step,rel,_⟩ := issue.privateStep.paired y same
    exact ⟨z,step,rel⟩

end SlotRetirement

theorem SlotChecked.run (h : SlotChecked w e sig i b c o)
    (owner : ∀ u : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some u → u.val = 0) :
    RunEdge w e sig i b c o := by
  rcases h with irq | ⟨_,_,_,write⟩
  · exact RunEdge.live irq.live
  · exact write.run owner

end Kernel.Proofs.Direct.NicBar
