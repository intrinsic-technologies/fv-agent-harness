import Kernel.Proofs.BusMemoryWords
import Kernel.Spec.Guarantees.AwsInterruptProfile

namespace Kernel.Proofs.Direct.InterruptFrame
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def pushed (b : X86.State Ram) (m : Uart.Bus) : Uart.Bus :=
  let m := memStore m 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector)
  let m := memStore m 0x1208ff0 (regRsp b)
  let m := memStore m 0x1208fe8 (expectedNmiSavedRflags b)
  let m := memStore m 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)
  memStore m 0x1208fd8 b.RIP

structure Saved (b : X86.State Ram) (m : Ram) : Prop where
  rip : WordAt m 0x1208fd8 b.RIP
  cs : WordAt m 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)
  flags : WordAt m 0x1208fe8 (expectedNmiSavedRflags b)
  rsp : WordAt m 0x1208ff0 (regRsp b)
  ss : WordAt m 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector)

variable {w : InitialWorld} {b : X86.State Ram} {m n : Ram} {p a v : Addr}

theorem inside (p : Addr) :
    NmiFrameBytes awsInterruptProfile p ↔ 0x1208fd8 ≤ p.toNat ∧ p.toNat < 0x1209000 :=
  Iff.rfl

private theorem below (m : Uart.Bus) (a x : Addr) ⦃p v : Addr⦄
    (prev : WordAt m.ram p v) (bounds : a.toNat + 8 ≤ p.toNat ∧ p.toNat + 8 ≤ 2^64) :
    WordAt (memStore m a x).ram p v := by
  have hf : Frame (fun q => p.toNat ≤ q.toNat) m.ram (memStore m a x).ram :=
    bus_store_frame _ _ _ ⟨by omega,fun _ h => .inr (Nat.le_trans bounds.1 h)⟩
  apply prev.frame hf
  intro i hi
  rw [addr_sum _ _ (by omega)]
  omega

theorem saved (b : X86.State Ram) (m : Uart.Bus) : Saved b (pushed b m).ram := by
  let m₁ := memStore m 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector)
  let m₂ := memStore m₁ 0x1208ff0 (regRsp b)
  let m₃ := memStore m₂ 0x1208fe8 (expectedNmiSavedRflags b)
  let m₄ := memStore m₃ 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)
  have ss := BusMemory.store_word m 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector)
  have rsp := BusMemory.store_word m₁ 0x1208ff0 (regRsp b)
  have flags := BusMemory.store_word m₂ 0x1208fe8 (expectedNmiSavedRflags b)
  have cs := BusMemory.store_word m₃ 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)
  have sp := below m₁ 0x1208ff0 (regRsp b)
  have fl := below m₂ 0x1208fe8 (expectedNmiSavedRflags b)
  have code := below m₃ 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector)
  have pc := below m₄ 0x1208fd8 b.RIP
  exact ⟨BusMemory.store_word m₄ 0x1208fd8 b.RIP,pc cs (by decide),
    pc (code flags (by decide)) (by decide),
    pc (code (fl rsp (by decide)) (by decide)) (by decide),
    pc (code (fl (sp ss (by decide)) (by decide)) (by decide)) (by decide)⟩

private theorem within (m : Uart.Bus) (a x : Addr)
    (bounds : 0x1208fd8 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1209000) :
    Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p) m.ram (memStore m a x).ram := by
  apply bus_store_frame
  refine ⟨by omega,?_⟩
  intro p hp
  rw [inside] at hp
  omega

theorem frame (b : X86.State Ram) (m : Uart.Bus) :
    Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p) m.ram (pushed b m).ram := by
  unfold pushed
  refine Frame.trans ?_ (within _ _ _ (by decide))
  refine Frame.trans ?_ (within _ _ _ (by decide))
  refine Frame.trans ?_ (within _ _ _ (by decide))
  refine Frame.trans ?_ (within _ _ _ (by decide))
  exact within _ _ _ (by decide)

def journal (b : X86.State Ram) : List (Addr × UInt8) :=
  BusMemory.entries 0x1208ff8 (BitVec.zeroExtend 64 b.SS.selector) ++
  BusMemory.entries 0x1208ff0 (regRsp b) ++
  BusMemory.entries 0x1208fe8 (expectedNmiSavedRflags b) ++
  BusMemory.entries 0x1208fe0 (BitVec.zeroExtend 64 b.CS.selector) ++
  BusMemory.entries 0x1208fd8 b.RIP

theorem chronological (b : X86.State Ram) (m : Uart.Bus) :
    (pushed b m).storesRev.reverse = m.storesRev.reverse ++ journal b := by
  simp only [pushed,BusMemory.chronological,journal,List.append_assoc]

private def block (a : Addr) : List Addr :=
  (List.range 8).map fun i => a + BitVec.ofNat 64 i

private theorem addresses (a x : Addr) :
    (BusMemory.entries a x).map Prod.fst = block a := by
  simp only [BusMemory.entries, List.map_map]
  rfl

private theorem reorder (a b c d e : List Addr) :
    (e ++ d ++ c ++ b ++ a).Perm (a ++ (b ++ (c ++ (d ++ e)))) := by
  refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
  refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
  refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
  exact List.perm_append_comm

theorem journal_addresses (b : X86.State Ram) :
    ((journal b).map Prod.fst).Perm (nmiFrameAddresses awsInterruptProfile) := by
  simp only [journal,List.map_append,addresses]
  have eq : nmiFrameAddresses awsInterruptProfile =
      block 0x1208fd8 ++ (block 0x1208fe0 ++ (block 0x1208fe8 ++
        (block 0x1208ff0 ++ block 0x1208ff8))) := by decide
  rw [eq]
  exact reorder _ _ _ _ _

theorem stores (b : X86.State Ram) (m : Uart.Bus) (h : m.storesRev = []) :
    (((pushed b m).storesRev.reverse).map Prod.fst).Perm
      (nmiFrameAddresses awsInterruptProfile) := by
  rw [chronological,h,List.reverse_nil,List.nil_append]
  exact journal_addresses b

private theorem off_uart (m : Uart.Bus) (a x : Addr) (low : a.toNat + 8 ≤ 2^30) :
    (memStore m a x).writesRev = m.writesRev :=
  (BusMemory.exact_log m a x low).2

theorem quiet (b : X86.State Ram) (m : Uart.Bus) : (pushed b m).writesRev = m.writesRev := by
  simp (config := {decide := true}) only [pushed,off_uart]

theorem status (b : X86.State Ram) (m : Uart.Bus) : (pushed b m).status = m.status := by
  simp only [pushed,BusMemory.status]

theorem Saved.spec (h : Saved b m) : NmiSavedFrameAt awsInterruptProfile b m :=
  ⟨h.rip.value,h.cs.value,h.flags.value,h.rsp.value,h.ss.value⟩

private theorem copy_word (h : WordAt m a v) (f : Frame (NmiFrameBytes awsInterruptProfile) m n)
    (bounds : 0x1208fd8 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1209000) : WordAt n a v := by
  apply h.frame f
  intro i hi
  rw [inside,addr_sum _ _ (by omega)]
  omega

theorem Saved.frame (h : Saved b m) (f : Frame (NmiFrameBytes awsInterruptProfile) m n) :
    Saved b n :=
  ⟨copy_word h.rip f (by decide),copy_word h.cs f (by decide),copy_word h.flags f (by decide),
    copy_word h.rsp f (by decide),copy_word h.ss f (by decide)⟩

theorem off_nic (hw : valid w) (hp : NmiFrameBytes awsInterruptProfile p) :
    ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  rw [inside] at hp
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
  omega

theorem Saved.service (hw : valid w) (h : Saved b m)
    (f : Frame (fun p => ¬ NicAsyncDmaMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) m n) : Saved b n :=
  h.frame (f.mono (fun _ hp ha =>
    off_nic hw hp (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid ha)))

end Kernel.Proofs.Direct.InterruptFrame
