import Harness.Proofs.ImageLayout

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

def CopyWrites (sp : Word) (dst : Fin 16) (x : Word) :=
  TableScratch sp dst x ∨ ProcRange dst 760 768 x

def CopiedImage (m m' : Ram) (dst src : Fin 16) : Prop :=
  (∀ i < 16384, CopiedEntry m m' dst src i) ∧
  (∀ i < 16384, CopiedHugeEntry m m' dst src i) ∧
  (imagePages m' dst = imagePages m src) ∧
  (SameAuthority m m') ∧
  (SameFds m m') ∧
  (∀ x, AllOfileBytes x ∨ AllPipeBytes x → m'[x]? = m[x]?) ∧
  (∀ x, FrozenPT dst x → m'[x]? = m[x]?) ∧
  (∀ s : Fin 16, s ≠ dst → ∀ x, RangeMask (c6iMetalLayout.slotBase s) (c6iMetalLayout.slotSize s) x →
    m'[x]? = m[x]?)

theorem CopiedImage.entries (h : CopiedImage m m' dst src) :
    ∀ i < 16384, CopiedEntry m m' dst src i :=
  h.1

theorem CopiedImage.hugeEntries (h : CopiedImage m m' dst src) :
    ∀ i < 16384, CopiedHugeEntry m m' dst src i :=
  h.2.1

theorem CopiedImage.pages (h : CopiedImage m m' dst src) :
    imagePages m' dst = imagePages m src :=
  h.2.2.1

theorem scratchRange (hx : TableScratch sp dst x) :
    0x1200000 ≤ x.toNat ∧ (x.toNat < sp.toNat ∨ 0x1a00000 ≤ x.toNat) := by
  have := ptNat dst; have := pageBounds dst
  unfold TableScratch StackPart PteBytes SliceBytes RangeMask at hx; omega

theorem imageFrame (fl : Flow r k l (CopyWrites sp dst)) (bound : sp.toNat ≤ 0x1600000)
    (entries : ∀ i < 16384, CopiedEntry (M r k) (M r l) dst src i)
    (hugeEntries : ∀ i < 16384, CopiedHugeEntry (M r k) (M r l) dst src i)
    (pages : imagePages (M r l) dst = imagePages (M r k) src) : CopiedImage (M r k) (M r l) dst src := by
  have lo (x : Word) (hx : CopyWrites sp dst x) : 0x1200000 ≤ x.toNat ∨ ProcRange dst 760 768 x :=
    hx.imp_left fun hs => (scratchRange hs).1
  refine ⟨entries,hugeEntries,pages,sameAuthority_of_flow fl ?_,sameFds_of_flow fl ?_,?_,?_,?_⟩
  · intro s x hx hit; have := lo x hit; unfold ProcRange at *; omega
  · intro s x hx hit; have := lo x hit; unfold ProcRange at *; omega
  · intro x hx; unfold AllOfileBytes AllPipeBytes at hx
    apply fl.frame x (.inl (by omega)); intro hit; have := lo x hit; unfold ProcRange at *; omega
  · intro x hx; apply fl.frame x (.inr (.inl hx.1))
    rintro (hs|hp)
    · exact maskTable bound hx hs
    · have : 0x1a00000 ≤ x.toNat := hx.1.1; unfold ProcRange at hp; omega
  · intro s ne x hx
    have sep := (by decide : ∀ a b : Fin 16, a ≠ b →
      (c6iMetalLayout.slotBase a).toNat + c6iMetalLayout.slotSize a ≤ (c6iMetalLayout.slotBase b).toNat ∨
      (c6iMetalLayout.slotBase b).toNat + c6iMetalLayout.slotSize b ≤ (c6iMetalLayout.slotBase a).toNat) s dst ne
    have := pageBounds s; unfold RangeMask at hx
    apply fl.frame x (.inr (.inr (by omega)))
    rintro (hs|hp)
    · exact maskHigh bound (by omega) (by unfold SliceBytes RangeMask; omega) hs
    · unfold ProcRange at hp; omega

end Channel
end JobChannel.HTTPS.Agent.Low
