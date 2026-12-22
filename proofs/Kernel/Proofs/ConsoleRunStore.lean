import Kernel.Proofs.HighCertSites
import Kernel.Proofs.EntryRestoreRepHandoff

namespace Kernel.Proofs.Direct.Console.PageStore
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open EntryRestore.Rep
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def put (p : Addr) (r : BitVec 3) (am : AddrMode) : Form where
  bytes := 0x88 :: am.modrm r :: am.tail
  book := record (2+am.tail.length) .store (fun _ => false)
  guard x := HighCert.Store x.ram (x.ea am (2+am.tail.length)) p 1
  eval x _ :=
    let k := 2+am.tail.length
    ⟨x.pc+BitVec.ofNat 64 k,x.regs,x.flags,.store p ((x.reg (gprNumber 0 0 r)).setWidth 8)⟩

theorem put_ok (p : Addr) (r : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) (hs : (gprNumber 0 0 r).toNat < 4) :
    HighCert.Verified (put p r am) := by
  intro inst _ _ s h _ hc g
  let k := 2+am.tail.length
  have a := h.armed
  have ea : am.addrAt s k = (project s).ea am k := effective s am k
  have guard : HighCert.Store s.external.ram (am.addrAt s k) p 1 := ea.symm ▸
    (show HighCert.Store s.external.ram ((project s).ea am k) p 1 from g)
  have len : (put p r am).bytes.length = k := by
    simp [put,k]; omega
  have step := IRQ.Library.Kernel.Proofs.Direct.HighCert.mov_m8_r8_step s a [] (by simp) (by decide)
    rfl rfl rfl r am hv (AddrContext.legacy s.DS am hx hb).toSeg (.inr hs)
    (encodedAt h.toCpuInput hc) (by have low := hc.low; rw [len] at low; exact low) p h.mapped guard
  refine ⟨⟨_,guard⟩,_,step,rfl,rfl,advancePC a.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  apply Eq.trans (bus_write _ _ _)
  change (Write.store p (((project s).reg (gprNumber 0 0 r)).setWidth 8)).bus s.external = _
  rfl

theorem put_local (p : Addr) (r am) (stable : ¬ HighCert.Dma p) :
    HighCert.Local (fun _ => False) (put p r am) := by
  apply HighCert.Form.local_of_mem
  intro x m fr g
  change HighCert.Store x.ram (x.ea am (2+am.tail.length)) p 1 at g
  exact ⟨g.transfer (fun _ => HighCert.Writable.readable) (HighCert.stableByte stable) fr,
    fun _ => rfl⟩

theorem put_present (p : Addr) (r am) : HighCert.LocalPresent (put p r am) := by
  intro x m fr g
  change HighCert.Store x.ram (x.ea am (2+am.tail.length)) p 1 at g
  exact ⟨g.replay (fun _ => HighCert.Writable.readable) fr,fun _ => rfl⟩

def dst (i : Nat) := Wipe.page.base + bump i

theorem high : BusMemory.High Wipe.page.linear Wipe.page.base 4096 := by
  constructor <;> decide

theorem inside {i : Nat} (hi : i < 4096) : Wipe.page.area (dst i) := by
  have bound := high.hi
  change Wipe.page.base.toNat ≤ (Wipe.page.base + BitVec.ofNat 64 i).toNat ∧
    (Wipe.page.base + BitVec.ofNat 64 i).toNat < Wipe.page.base.toNat + 4096
  rw [addr_sum _ _ (by omega)]
  omega

theorem offDma {i : Nat} (hi : i < 4096) : ¬ HighCert.Dma (dst i) := by
  have lo : 2^32 ≤ (dst i).toNat := (high.byte hi).1
  unfold HighCert.Dma
  omega

theorem region {m : Ram} (back : Wipe.page.backed m) :
    HighCert.Store m Wipe.page.linear Wipe.page.base 4096 :=
  ⟨.inl high,fun _ hi => back _ (inside hi)⟩

def macOp (i : Nat) := put (dst (1056+i)) 2 (.sib 7 (some 1) 0 (.d32 0x420))

variable {x : View} {i : Nat}

theorem ip208c16 (hi : i < 6) :
    HighCert.Site (fun _ => False) 0x208c16 (macOp i) :=
  ⟨put_ok _ _ _ (by unfold AddrMode.Valid; decide) rfl rfl (by decide),
    put_local _ _ _ (offDma (by omega)),by dsimp only [macOp,put]; decide +kernel,
    by intro s t; rfl,put_present _ _ _⟩

theorem mac_guard (back : Wipe.page.backed x.ram) (hi : i < 6)
    (di : x.regs[7] = Wipe.page.linear) (cx : x.regs[1] = bump i) :
    (macOp i).guard x := by
  change HighCert.Store x.ram (x.regs[7] + (x.regs[1] <<< 0) + bump 1056) (dst (1056+i)) 1
  rw [BitVec.shiftLeft_zero,di,cx,BitVec.add_assoc,bump_add,Nat.add_comm i 1056]
  exact (region back).sub (1056+i) 1 (by omega)

end Kernel.Proofs.Direct.Console.PageStore
