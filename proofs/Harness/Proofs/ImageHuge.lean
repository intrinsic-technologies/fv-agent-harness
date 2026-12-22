import Harness.Proofs.ImageLoop
import Harness.Proofs.ImageHugeSetup
import Harness.Proofs.ImageHugeLoop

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

theorem imageHuge (o : Ordinary r) (h : Reached r k root 0x20bca9)
    (g : ImageRegs r k sp b dst src 16384) (bound : b.toNat ≤ 0x1600000)
    (blo : 0x20d210+96 ≤ b.toNat) (rsp : sp = b - 80)
    (cells : Space (M r k) (b-40) 7) (map : ForkMap r k root dst) (imgs : Images (M r k) dst src)
    (tgt : Contains (M r k) (b-48) (c6iMetalLayout.slotPml4 dst))
    (base : Contains (M r k) (b-56) (c6iMetalLayout.slotBase dst))
    (srcptr : Contains (M r k) (b-64) (c6iMetalLayout.slotPml4 src + 0x23000))
    (fits : ∀ i, i < Hybrid.hugePages src → ¬ inactivePte (imageEntry (M r k) src (16384+i)) → i < Hybrid.hugePages dst) :
    ∃ l, Reached r l root 0x20bd7d ∧ reg (stage r l) 4 = sp ∧ reg (stage r l) 5 = b ∧
      Flow r k l (HugeScratch (b-40) dst) ∧ ∀ i < 16384, CopiedHugeEntry (M r k) (M r l) dst src i := by
  have lo : 96 ≤ b.toNat := by omega
  have pos := imageSpillNat lo
  have spBound : sp.toNat ≤ 0x1600000 := by rw [rsp]; omega
  obtain ⟨cell,room⟩ := imageSpillSpace cells
  rw [←rsp] at room
  obtain ⟨d,st,regs,cx⟩ := imageHugeSelect o h g tgt
  have pre := Flow.plain (P := fun _ => False) st
  obtain ⟨start,init,locals,spills⟩ := imageHugeSpill o d regs cx lo rsp (pre.cell cell)
    (pre.cell tgt.toCell) (base.move st.frame) (srcptr.move st.frame)
  have hd := (Flow.plain st).trans spills
  have cap : (b-40).toNat ≤ 0x1600000 := by omega
  have sep : ∀ x, StackPart (b-40) x → x.toNat < 0x1600000 :=
    fun _ hx => Nat.lt_of_lt_of_le hx.2 cap
  have pref : Flow r k (k+7+8) (TableScratch (b-40) dst) := hd.allow fun _ => Or.inl
  obtain ⟨l,done,out,fl,copied⟩ := imageHugeLoop o start init locals spBound (flowSpace hd room)
    (map.flow pref (fun _ => maskTable cap)) (imgs.flow pref cap) (by
      intro i hs
      rw [imgs.readHuge pref cap (Nat.lt_of_lt_of_le hs (Hybrid.hugePages_le src))]
      exact fits i hs) (Nat.le_refl 16384)
  rw [ite_eq_right (Nat.lt_irrefl _)] at done
  refine ⟨l,done,out.ptr,out.frame,(hd.allow (fun _ => Or.inl)).trans (fl.allow ?_),?_⟩
  · rintro x (stack|hit)
    · exact .inl ⟨stack.1,by have := stack.2; rw [rsp] at this; omega⟩
    · exact .inr hit
  · intro i hi
    exact (copied i hi).beforeLowFlow imgs hd sep hi

end Channel
end JobChannel.HTTPS.Agent.Low
