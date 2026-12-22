import Harness.Proofs.ImageHugeStep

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

theorem hugeEntryApart (bound : sp.toNat ≤ 0x1600000) (hi : i < 16384) (hj : j < 16384)
    (ne : j ≠ i) (hit : HugeEntryWrites sp dst i x) :
    ¬RangeMask (ptCell dst (16384+j)) 8 x ∧
    ∀ t < 512, ¬RangeMask (hugeFrame dst j + num (4096*t)) 4096 x := by
  have := hugeCellNat dst hi
  have := hugeCellNat dst hj
  have := ptNat dst
  have := pageBounds dst
  rcases hit with ⟨_,h|⟨n,hn,h⟩⟩|h
  · constructor
    · unfold StackPart RangeMask at *; omega
    intro t ht; have := hugeSubpageNat dst hj ht
    unfold StackPart RangeMask at *; omega
  · have := hugeSubpageNat dst hi hn
    constructor
    · unfold RangeMask at *; omega
    intro t ht; have := hugeSubpageNat dst hj ht
    unfold RangeMask at *; omega
  · constructor
    · unfold RangeMask at *; omega
    intro t ht; have := hugeSubpageNat dst hj ht
    unfold RangeMask at *; omega

theorem imageHugeLoop (o : Ordinary r) (h : Reached r k root 0x20bd03)
    (g : ImageHugeRegs r k sp b dst src 0) (locals : ImageHugeLocals (M r k) sp b dst src)
    (bound : sp.toNat ≤ 0x1600000) (room : Space (M r k) sp 2)
    (map : ForkMap r k root dst) (imgs : Images (M r k) dst src)
    (fits : ∀ i, i < Hybrid.hugePages src → ¬ inactivePte (imageEntry (M r k) src (16384+i)) →
      i < Hybrid.hugePages dst) (le : i ≤ 16384) :
    ∃ l, Reached r l root (if i < 16384 then 0x20bd03 else 0x20bd7d) ∧
      ImageHugeRegs r l sp b dst src i ∧ Flow r k l (HugeScratch sp dst) ∧
      ∀ j < i, CopiedHugeEntry (M r k) (M r l) dst src j := by
  induction i with
  | zero => exact ⟨_,h,g,.refl,by intros; omega⟩
  | succ i ih =>
    have lt : i < 16384 := le
    obtain ⟨l,d,gl,fl,prev⟩ := ih (by omega)
    rw [ite_eq_left lt] at d
    have pre := fl.allow (fun _ => hugeScratchTable)
    obtain ⟨u,step,gu,fl',copied⟩ := imageHugeStep o d gl (locals.move bound pre) lt bound
      (flowSpace fl room) (map.flow pre (fun _ => maskTable bound)) (imgs.flow pre bound)
      (by rw [imgs.readHuge pre bound lt]; exact fits i)
    obtain ⟨done,st,gn⟩ := imageHugeNext o step gu lt
    have last := fl'.trans (.plain st)
    refine ⟨_,done,gn,fl.trans (last.allow fun _ => hugeEntryTable lt),?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j
      exact (copied.before imgs pre bound lt).after imgs ((fl.join fl').allow fun _ _ => True.intro)
        (P := fun _ => False) (.plain st) (fun _ _ => id) (fun _ _ _ _ => id) lt
    have hj' : j < 16384 := by omega
    exact (prev j (by omega)).after imgs (fl.allow fun _ _ => True.intro) last
      (fun _ hx hit => (hugeEntryApart bound lt hj' eq hit).1 hx)
      (fun t ht _ hx hit => (hugeEntryApart bound lt hj' eq hit).2 t ht hx) hj'

end Channel
end JobChannel.HTTPS.Agent.Low
