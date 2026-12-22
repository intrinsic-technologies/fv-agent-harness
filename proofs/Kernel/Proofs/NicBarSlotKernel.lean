import Kernel.Proofs.NicBarSlotPlan
import Kernel.Proofs.HighCertKernel
import Kernel.Proofs.BootContinuationSlotRoot
import Kernel.Proofs.FlowCertService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b c : PlatformState} {o : StepObs} {pc next : Addr}
  {r : BitVec 5} {off : Nat} {src : BitVec 3}

omit [Kernel.Proofs.NetworkConfig] in
theorem Tables.ofImage {m : Ram} {cr : Addr} (image : UserState.Image m)
    (root : Schedule.Rooted m cr) : Tables m cr := by
  refine ⟨image.devices,?_⟩
  rcases root.path with eq | ⟨u,eq,_⟩
  · exact .inl ⟨eq,image.boot⟩
  · exact .inr ⟨u,eq,(image.slots u).mmio⟩

def KernelChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => SlotModel.KernelInterruption w e sig i b c o ∨
    ∃ next off src, SlotRetirement w e sig next off src i b c o

structure KernelResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (next : Addr) (off : Nat) (src : BitVec 3) (i : Nat) (b : PlatformState) (j : Nat)
    (c : PlatformState) : Prop where
  ready : SlotModel.HighCert.Ready w e c
  kernel : SlotModel.KernelState c
  kept : SlotModel.Kept b c
  data : SlotModel.DataKept b c
  maps : Tables c.cpu.external c.cpu.CR3
  backed : Backed c.cpu.external
  pc : c.cpu.RIP = next
  regs : c.cpu.GPR = b.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  last : ∃ k a o, j = k+1 ∧ Span e sig (SlotModel.KernelInterruption w e sig) i b k a ∧
    Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
    Edge e sig k a c o ∧ SlotRetirement w e sig next off src k a c o

theorem KernelResult.slotResult (h : KernelResult w e sig next off src i b j c) :
    SlotResult w e sig next off src i b j c := by
  obtain ⟨k,a,r,idx,path,mt,fr,edge,done⟩ := h.last
  exact ⟨⟨h.ready.toReady,h.kernel.segments,h.maps,h.backed⟩,h.kept,h.pc,h.regs,h.flags,
    k,a,r,idx,path.map (fun _ _ _ _ _ irq => irq.interruption),mt,fr,edge,done⟩

theorem Issued.highSlot {t : BusCpu} (issue : Issued w e b t next off (.reg src))
    (pre : SlotModel.HighCert.Ready w e b) (post : SlotReady w e (complete e b t).1) :
    SlotModel.HighCert.Ready w e (complete e b t).1 := by
  have kept := issue.keptSlot pre.toReady
  refine ⟨post.live,?_,?_⟩
  · rw [kept.root]
    exact pre.root.frame kept.tables
  · have dma : FlowCert.DmaBacked t.external.ram := by
      rw [issue.ram]
      exact pre.aperture.write (.store (ptr off) ((Source.reg src).value (view b)))
    exact dma.complete e b

namespace KernelChecked
variable (h : KernelChecked w e sig i b c o)
include h

theorem slot : SlotChecked w e sig i b c o := h.imp (fun p => p.interruption) id

theorem run (owner : ∀ u : Fin 16, c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some u → u.val = 0) :
    RunEdge w e sig i b c o := h.slot.run owner

theorem root : c.cpu.CR3 = b.cpu.CR3 := by
  rcases h with irq|⟨_,_,_,ret⟩
  · exact irq.root
  obtain ⟨_,issue,rfl,_⟩ := ret.bus
  exact Eq.trans (congrArg (·.CR3) issue.fixed) (SlotModel.Kept.raise b (sig i)).root

theorem priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0 := by
  rcases h with irq|⟨_,_,_,ret⟩
  · exact irq.priv
  obtain ⟨_,issue,rfl,_⟩ := ret.bus
  exact ⟨ret.before.live.core.priv,Eq.trans (congrArg (·.CPL) issue.fixed)
    (ret.before.live.raise _).core.priv⟩

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) := by
  rcases h with irq|⟨_,_,_,ret⟩
  · exact irq.replays
  obtain ⟨_,issue,_⟩ := ret.bus
  exact .realizes issue.step issue.raw

theorem modelReplay : BootPair.ModelReplay w e sig i b := by
  rcases h with irq|⟨_,_,_,ret⟩
  · exact irq.modelReplay
  · exact ret.modelReplay

end KernelChecked

end Kernel.Proofs.Direct.NicBar
