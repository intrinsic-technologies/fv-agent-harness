import Harness.Proofs.BusPhysical

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

theorem Active.rebind {j : Nat} (h : @Active (binding r k) root s) :
    @Active (binding r j) root s := by
  letI := binding r k
  exact @Active.mk (binding r j) root s h.cpu h.running
    (@DecoderFeatures.mk (binding r j) _ _ h.decoder.lzcnt h.decoder.mmx h.decoder.sse
      h.decoder.sse2 h.decoder.cetSS h.decoder.cmpxchg16b) h.kernel h.rpl h.csCode h.csData
    h.stack h.ssCode h.ssData h.dsCode h.dsData h.cr3eq h.kernelRoot h.aligned h.rootBound
    h.cr0 h.cr4 h.pks h.maxPA h.smrr h.memoryType h.lam h.lass h.lamSup h.lassOff h.tables

theorem awayTable (r : KernelRun) (x : Word) (hx : TableBytes c6iMetalLayout x) :
    ¬ (Boot.card r.world.deviceMac).writable x := by
  have lo := hx.1
  have hi := hx.2
  have upper : c6iMetalLayout.pageTables.base.toNat + c6iMetalLayout.pageTables.size ≤
      (Boot.card r.world.deviceMac).bar0Range.base.toNat := by
    change c6iMetalLayout.pageTables.base.toNat + c6iMetalLayout.pageTables.size ≤ 0xa8000000
    decide
  have lower : (Boot.card r.world.deviceMac).dma.base.toNat + (Boot.card r.world.deviceMac).dma.size ≤
      c6iMetalLayout.pageTables.base.toNat := by
    change c6iMetalLayout.nicDma.base.toNat + c6iMetalLayout.nicDma.size ≤ c6iMetalLayout.pageTables.base.toNat
    decide
  rintro (dma | bar)
  · exact Nat.not_lt_of_ge (Nat.le_trans lower lo) dma.2
  · exact Nat.not_lt_of_ge (Nat.le_trans upper bar.1) hi

structure Ordinary (r : KernelRun) : Prop where
  booted : Kernel
  clear : r.signals = noSignals

def quietResult (r : KernelRun) (k : Nat) (t : Cpu) :=
  Device.processor r.env (before r k) = (some (.next (raw t)),[])

theorem quietResult.next (h : quietResult r k t) (o : Ordinary r) :
    stage r (k+1) = {t with external := (stage r (k+1)).external} := by
  have st := cpuNext (r := r) (n := k) (v := raw t) (congrArg Prod.fst h)
  unfold Platform.step at st
  dsimp only at st
  unfold quietResult Device.processor at h
  rw [h] at st
  have ret {b : PlatformState} {log : StepObs} {rd : List PortReadEvent}
      {wr : List PortWriteEvent} {prints : List Uart.Write}
      (result : retire r.env (before r k) (raw t) rd wr prints = .next b log) :
      b.cpu = {raw t with external := b.cpu.external} := by
    unfold retire at result
    cases result
    rfl
  have same := ret st
  have eq : before r (k+1) = r.state (k+1) := by
    rw [before_eq]
    rw [show r.signals (k+1) = none by rw [o.clear]; rfl]
    rfl
  unfold stage
  rw [eq]
  dsimp only
  rw [same]
  rfl

theorem quietResult.ready (h : quietResult r k t) (o : Ordinary r) (cov : r.Covered k)
    (ok : @Active (binding r k) root t) : @Active (binding r (k+1)) root (stage r (k+1)) := by
  letI := binding r k
  apply Active.rebind (k := k)
  apply ok.of_fixedPart
  · rw [h.next o]
    rfl
  · apply ok.tables.of_agree
    intro x hx
    rw [stage_ram]
    exact Device.outside o.booted cov (congrArg Prod.fst h) (awayTable r x hx)

abbrev Reached (r : KernelRun) (k : Nat) (root p : Word) :=
  @At (binding r k) root (stage r k) p (r.Covered k)

theorem quietResult.atNext (h : quietResult r k t) (o : Ordinary r)
    (ok : @Active (binding r k) root t) (dest : t.RIP = p) (covered : r.Covered k) :
    Reached r (k+1) root p := by
  letI := binding r (k+1)
  have more : r.Covered (k+1) := covered_succ_iff.mpr
    ⟨covered, fun gap => gap.not_retires ⟨_,_,
      cpuNext (r := r) (n := k) (v := raw t) (congrArg Prod.fst h)⟩⟩
  constructor
  · exact h.ready o covered ok
  · rw [h.next o]; exact dest
  · rw [stage_ram]; exact image o.booted.confinement r _ more
  · exact more

end JobChannel.HTTPS.Agent.Low
