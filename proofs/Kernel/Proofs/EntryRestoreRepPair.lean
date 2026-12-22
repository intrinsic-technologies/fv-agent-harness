import Kernel.Proofs.EntryRestoreRepReplay
import Kernel.Proofs.BootBookState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.PageTable
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {j : Wipe} {i : Nat} {w : InitialWorld} {source tail : PlatformEnv}
  {x y : PlatformState} {s : GrubBoot.State} {original : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem declared {p : Addr} (hp : j.area p) (hw : valid w) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p :=
  Classical.byContradiction fun outside => (separated hp hw).1 (.inr (.inr outside))

omit [Kernel.Proofs.NetworkConfig] in
theorem normalizedRel (rel : BootPair.Rel w s original x y) :
    BootPair.Rel w s original (normalized x) (normalized y) :=
  ⟨rel.index,rel.tsc,rel.cursor,rel.nic,rel.trace,
    congrArg (fun u => clearRep (clearResumeFlag u)) rel.cpu,rel.mem,rel.outside⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Cursor.shift (h : Cursor j i y) (rel : BootPair.Rel w s original x y)
    (hw : valid w) : Cursor j i x := by
  have gpr := congrArg (·.GPR) rel.cpu
  refine ⟨h.left,?_,?_,?_,?_,?_,?_,?_,
    h.pt.frame (rel.support.mono fun _ hp => .inr (.inl hp)),?_⟩
  · exact (congrArg (·.RIP) rel.cpu).trans h.ip
  · rw [regRdi,gpr]
    exact h.dst
  · rw [regRax,gpr]
    exact h.zero
  · rw [regRcx,gpr]
    exact h.remaining
  · rw [rel.cpu]
    exact h.es
  · rw [rel.cpu]
    exact h.df
  · exact (congrArg (·.CR3) rel.cpu).trans h.root
  · intro p hp
    change (PhysicalMemory.read x.cpu.external p).isSome
    rw [rel.mem _ (declared hp hw)]
    exact h.mem p hp

theorem Cursor.pair (rel : BootPair.Rel w s original x y)
    (suffix : GrubBoot.Suffix source tail s)
    (h : Cursor j i y) (ready : Live.Ready w tail (normalized y)) (clear : ¬ Resume.Pending y) :
    ∃ u, BusStep source x u ∧ BootPair.BusPair w s original u (j.postCpu i tail y) ∧
      CpuNoMmioReads w source x := by
  have hw := ready.cpu.world
  have left := h.shift rel hw
  have cpu := (normalizedRel rel).cpuBoundary suffix ready.cpu
  have safe := rel.clear clear
  let u := j.postCpu i source x
  refine ⟨u,left.fromCpu cpu safe,⟨?_,?_,?_,?_,?_,?_⟩,left.noMmio cpu safe⟩
  · exact congrArg (List.cons ("isa.memory","store")) rel.trace
  · exact congrArg (fun z : X86.State Ram =>
      {result .q (j.ptr i) {z with external := (input source x).external} with
        external := u.external}) rel.cpu
  · unfold u
    rw [left.store,h.store,BusMemory.writes _ _ _ (left.offUart hw),
      BusMemory.writes _ _ _ (h.offUart hw)]
    rfl
  · unfold u
    rw [left.store,h.store,BusMemory.stores,BusMemory.stores]
    rfl
  · unfold u
    rw [left.store,h.store,bus_store_ram,bus_store_ram]
    have mem : Frame (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) y.cpu.external x.cpu.external := rel.mem
    exact mem.storeBoth _ _
  · intro p outside
    exact (left.frame source p (fun hit => outside (declared hit hw))).trans (rel.outside p outside)

end Kernel.Proofs.Direct.EntryRestore.Rep.Wipe
