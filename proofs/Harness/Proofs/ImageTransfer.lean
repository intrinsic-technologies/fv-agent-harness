import Harness.Proofs.ImageSpills
import Harness.Proofs.ImageScan

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

theorem basePreserved (h : CopiedEntry (M r k) (M r l) dst src i) (imgs : Images (M r k) dst src)
    (first : Flow r k l (TableScratch sp dst)) (fl : Flow r l u (HugeScratch sp dst))
    (bound : sp.toNat ≤ 0x1600000) (lt : i < 16384) :
    CopiedEntry (M r k) (M r u) dst src i := by
  have := ptCellNat dst lt
  have := ptNat dst
  have := pageNat (i := i) dst (by omega)
  have := pageBounds dst
  apply h.after imgs (first.allow fun _ _ => True.intro) fl _ _ lt
  all_goals
    intro x hx hit
    unfold HugeScratch StackPart PteBytes SliceBytes RangeMask at *
    omega

theorem imageTransfer (o : Ordinary r) (h : Reached r k root 0x20bc02)
    (g : CheckedImage r k b dst src) (bound : b.toNat ≤ 0x1600000)
    (lo : 0x20d210+96 ≤ b.toNat) (cells : Space (M r k) (b-40) 7)
    (live : LiveTables (M r k)) (ready : CopyReady r k root dst src)
    (fits : ¬BeyondSlot (M r k) src (Hybrid.hugePages dst)) :
    ∃ l, Reached r l root 0x20bd7d ∧ reg (stage r l) 4 = b-80 ∧
      Flow r k l (TableScratch (b-40) dst) ∧
      (∀ i < 16384, CopiedEntry (M r k) (M r l) dst src i) ∧
      ∀ i < 16384, CopiedHugeEntry (M r k) (M r l) dst src i := by
  have small : 96 ≤ b.toNat := by omega
  have pos := imageSpillNat small
  have cap : (b-40).toNat ≤ 0x1600000 := by omega
  have bottom : (b-80).toNat ≤ 0x1600000 := by omega
  obtain ⟨d,g1,spill,init⟩ := imageStart o h g small cells live ready
  have start : Flow r k (k+19) (TableScratch (b-40) dst) := init.allow fun _ => Or.inl
  have base := ready.imgs.flow start cap
  obtain ⟨j,pc,g2,fl,entries⟩ := imageLoop (i := 16384) o d g1 bottom
    (flowSpace start (imageSpillSpace cells).2) (ready.map.flow start (fun _ => maskTable cap)) base
    (Nat.le_refl _)
  have mid := start.trans (fl.allow (Q := TableScratch (b-40) dst) fun _ hit =>
    hit.imp_left fun hx => ⟨hx.1,by have := hx.2; omega⟩)
  have local' := spill.move bound small fl
  have fits' : ∀ i, i < Hybrid.hugePages src →
      ¬ inactivePte (imageEntry (M r j) src (16384+i)) → i < Hybrid.hugePages dst := by
    intro i hs active
    have lt := Nat.lt_of_lt_of_le hs (Hybrid.hugePages_le src)
    rw [ready.imgs.readHuge mid cap lt] at active
    exact Nat.lt_of_not_ge fun ge => fits ⟨⟨i,lt⟩,ge,hs,active⟩
  obtain ⟨l,done,ptr,_,big,huge⟩ := imageHuge o pc g2 bound lo rfl (flowSpace mid cells)
    (ready.map.flow mid (fun _ => maskTable cap)) (ready.imgs.flow mid cap)
    local'.target local'.base local'.source fits'
  refine ⟨l,done,ptr,mid.trans (big.allow fun _ => hugeScratchTable),?_,?_⟩
  · intro i hi
    exact basePreserved ((entries i hi).before ready.imgs start cap hi) ready.imgs mid big cap hi
  · intro i hi
    exact (huge i hi).before ready.imgs mid cap hi

end Channel
end JobChannel.HTTPS.Agent.Low
