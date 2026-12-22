import Kernel.Proofs.RunServiceRelease
import Kernel.Proofs.NicBar
import Kernel.Proofs.NetRunRepost

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {v : BitVec 32}
  {h pos id r : Nat} {c : RxCompletion} {live : List RxCompletion}
  {P : History} {d : Ena.Device}

def Posted (m : Ram) (pos id : Nat) :=
  ∃ data, readBytes m (NetRun.rxEntry pos) 16 = some data ∧ RxPost.Wire pos id data

theorem Posted.stores (hid : id < 32)
    (back : ∀ i < 16, (peek m (BitVec.ofNat 64 (NetRun.rxEntry pos + i))).isSome) :
    Posted (NetRun.rxStored m pos id) pos id := by
  exact ⟨NetRun.rxBytes m pos id,NetRun.rx_reposted m pos id back,hid,NetRun.rx_fields m pos id hid⟩

theorem Posted.frame (post : Posted m pos id)
    (mem : ∀ i < 16, peek n (BitVec.ofNat 64 (NetRun.rxEntry pos+i)) =
      peek m (BitVec.ofNat 64 (NetRun.rxEntry pos+i))) : Posted n pos id := by
  obtain ⟨data,rd,tag⟩ := post
  exact ⟨data,(Service.read_agree mem).trans rd,tag⟩

theorem Posted.dma (post : Posted m pos id) (mem : Frame c6iMetalLayout.nicDma.contains m n) :
    Posted n pos id := by
  apply post.frame
  intro i lt
  have bound : 0x1606000 ≤ NetRun.rxEntry pos ∧ NetRun.rxEntry pos + 16 ≤ 0x1607000 :=
    NetRun.rx_bound pos
  apply mem
  change 0x1600000 ≤ (BitVec.ofNat 64 _).toNat ∧ (BitVec.ofNat 64 _).toNat < 0x1a00000
  rw [addr_nat (by omega)]
  omega

theorem store_dma (m : Ram) {off : Nat} (bound : off + 4 ≤ barSize) (v : BitVec 32) :
    Frame c6iMetalLayout.nicDma.contains m (NicBar.store m off v) := by
  intro p hp
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
  change off + 4 ≤ 0x2000 at bound
  unfold NicBar.store
  apply memStore_getElem?_of_ne
  intro j lt eq
  rw [← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat eq
  rw [addr_nat (by omega)] at same
  omega

theorem ack_dma (s : Kernel.Proofs.Checked.Ena.Step cfg m) {off : Nat} (bound : off + 4 ≤ barSize) :
    Frame c6iMetalLayout.nicDma.contains s.ram (setReg s off sentinel.toNat).ram := by
  rw [(Service.Shadow.write s bound _).2,Service.bar_base]
  change off + 4 ≤ 0x2000 at bound
  change Frame _ _ (put _ (0xa8000000 + off) _ _)
  apply Frame.block _ _ _ _ (by omega)
  intro p hp
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000 at hp
  omega

theorem rx_handle (enabled : Enabled s.nic) (word : UInt32) :
    handle s ⟨Reg.rxSqDb,word⟩ =
      ioNotify (setReg s Reg.rxSqDb sentinel.toNat) false word.toNat := by
  have same := (Service.Shadow.write s (off := Reg.rxSqDb) (by decide) sentinel.toNat).1
  simp only [handle,same,enabled.1]
  rfl

theorem rx_events (idle : barEvents cfg m = []) (word : v.toNat < 65536) :
    barEvents cfg (NicBar.store m Reg.rxSqDb v) = [⟨Reg.rxSqDb,v.toNat.toUInt32⟩] := by
  rw [NicBar.events_store idle (by decide)]
  apply ite_eq_right
  intro eq
  have bad : v.toNat % 4294967296 = 4294967295 := congrArg UInt32.toNat eq
  omega

theorem Owned.capture (a : Owned P h (c :: live) r (beginStep cfg d m))
    (dma : cfg.dma = c6iMetalLayout.nicDma) (idle : barEvents cfg m = [])
    (word : v.toNat = (h+33)%65536) (desc : Posted m (h+32) c.id) :
    Owned P (h+1) live r (handled cfg d (NicBar.store m Reg.rxSqDb v)) := by
  let init := beginStep cfg d (NicBar.store m Reg.rxSqDb v)
  let ack := setReg init Reg.rxSqDb sentinel.toNat
  have bound : Reg.rxSqDb + 4 ≤ barSize := by decide
  have cpu := store_dma m bound v
  have mem : Frame c6iMetalLayout.nicDma.contains m ack.ram := cpu.trans (ack_dma init bound)
  have same : ack.nic = d := (Service.Shadow.write init bound sentinel.toNat).1
  have pre : Owned P h (c :: live) r ack := by
    constructor
    · rw [same]
      exact a.ring.frame (mem.mono fun _ hp => by
        change 0x1600000 ≤ _ ∧ _ < 0x1a00000
        unfold RxRegion at hp
        omega)
    · rw [same]; exact a.enabled
    · rw [same]; exact a.count
  obtain ⟨data,rd,wire⟩ := desc.dma mem
  have small : v.toNat < 65536 := by omega
  have value : v.toNat.toUInt32.toNat = (h+33)%65536 := by
    change v.toNat % 4294967296 = _
    omega
  rw [handled,rx_events idle small,List.foldl_cons,List.foldl_nil,
    rx_handle (s := init) a.enabled,value]
  exact pre.repost dma rd wire

end Kernel.Proofs.Direct.RunService
