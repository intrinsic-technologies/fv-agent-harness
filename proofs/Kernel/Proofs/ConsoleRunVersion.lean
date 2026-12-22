import Kernel.Proofs.ConsoleRunPageImmediate
import Kernel.Proofs.ConsoleRunStoreOp

namespace Kernel.Proofs.Direct.Console.PageStore
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def versionOp : Form where
  bytes := [0xc6,0x07,0x01]
  book := Direct.record 3 .store (fun _ => false)
  guard x := HighCert.Store x.ram (x.ea (.base 7 .none) 3) (dst 0) 1
  eval x _ := ⟨x.pc + 3,x.regs,x.flags,.store (dst 0) 1#8⟩

theorem version_ok : HighCert.Verified versionOp := by
  intro inst _ _ s h _ hc g
  let am := AddrMode.base 7 .none
  have a := h.armed
  have ea : am.addrAt s 3 = (project s).ea am 3 := effective s am 3
  have guard : HighCert.Store s.external.ram (am.addrAt s 3) (dst 0) 1 := ea.symm ▸
    (show HighCert.Store s.external.ram ((project s).ea am 3) (dst 0) 1 from g)
  have bytes : versionOp.bytes = ([] ++ 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 1#8)) := by
    rw [immBytes_eight]
    dsimp only [versionOp,am]
    decide +kernel
  have code := hc
  rw [bytes] at code
  have step := IRQ.Library.Kernel.Proofs.Direct.Console.PageStore.immediateStep s a []
    (by simp) (by decide) rfl rfl rfl am (by dsimp only [am]; unfold AddrMode.Valid; decide)
    (AddrContext.legacy s.DS am rfl rfl).toSeg 1#8
    (encodedAt h.toCpuInput code) hc.low (dst 0) h.mapped guard
  refine ⟨⟨_,guard⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  rfl

theorem version_local : HighCert.Local noneHeld versionOp := by
  apply HighCert.Form.local_of_mem
  intro x m fr g
  change HighCert.Store x.ram (x.ea (.base 7 .none) 3) (dst 0) 1 at g
  exact ⟨g.transfer (fun _ => HighCert.Writable.readable)
    (HighCert.stableByte (offDma (by decide : 0 < 4096))) fr,fun _ => rfl⟩

theorem version_present : HighCert.LocalPresent versionOp := by
  intro x m fr g
  change HighCert.Store x.ram (x.ea (.base 7 .none) 3) (dst 0) 1 at g
  exact ⟨g.replay (fun _ => HighCert.Writable.readable) fr,fun _ => rfl⟩

theorem version_public (w : InitialWorld) : HighCert.Public w versionOp := by
  intro hw x m fr g
  change HighCert.Store x.ram (x.ea (.base 7 .none) 3) (dst 0) 1 at g
  refine ⟨g.frame (fr.mono ?_),fun _ => rfl⟩
  intro p hp
  have eq : p = dst 0 := by
    rw [addr_eq]
    unfold Window at hp
    omega
  exact eq.symm ▸ fun hit => (Wipe.separated (inside (by decide : 0 < 4096)) hw).1 (.inr (.inl hit))

theorem ip208bfb : HighCert.Site noneHeld 0x208bfb versionOp :=
  ⟨version_ok,version_local,by dsimp only [versionOp]; decide +kernel,
    by intro s t; rfl,version_present⟩

theorem version {x : View} (back : Wipe.page.backed x.ram)
    (ip : x.pc = 0x208bfb) (di : x.regs[7] = Wipe.page.linear) :
    Operation x 0x208bfb 0x208bfe (dst 0) 1#8 versionOp := by
  refine ⟨ip208bfb,by decide,inside (by decide),ip,?_,version_public,?_⟩
  · change HighCert.Store x.ram (x.regs[7] + 0#64) (dst 0) 1
    rw [di]
    exact (region back).sub 0 1 (by decide)
  · intro sample
    change Effect.mk (x.pc + 3) x.regs x.flags (.store (dst 0) 1#8) = _
    rw [ip]
    rfl

end Kernel.Proofs.Direct.Console.PageStore
