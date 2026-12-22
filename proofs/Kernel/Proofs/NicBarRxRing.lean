import Kernel.Proofs.FlowCertDma
import Kernel.Proofs.NetRunRepost
import Kernel.Proofs.NicBarRx
import Kernel.Proofs.NicBar

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def RxRing (p : Addr) : Prop := enaRxSqBase ≤ p.toNat ∧ p.toNat < enaRxSqBase + enaRingPageSize

variable {m n : Ram} {k pos : Nat} {cfg : Ena.Config}

theorem rxByte (pos i : Nat) (hi : i < 16) :
    RxRing (BitVec.ofNat 64 (NetRun.rxEntry pos + i)) := by
  have bound := NetRun.rx_bound pos
  have fit : enaRxSqBase + enaRingPageSize < 2^64 := by decide
  unfold RxRing
  rw [addr_nat (by omega)]
  omega

theorem RxRing.dma {p : Addr} (hp : RxRing p) : FlowCert.Dma p := by
  change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hp
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  omega

theorem rxRead (fr : Frame RxRing m n) (pos : Nat) :
    readBytes n (NetRun.rxEntry pos) 16 = readBytes m (NetRun.rxEntry pos) 16 :=
  Service.read_agree fun i hi => fr _ (rxByte pos i hi)

theorem RxEntries.frame (h : RxEntries m k) (fr : Frame RxRing m n) : RxEntries n k := by
  intro pos hp
  rw [rxRead fr]
  exact h pos hp

theorem poolFrame (fr : Frame RxRing m n) : firstPool n = firstPool m := by
  have eq : rxImage n = rxImage m := by
    funext j
    unfold rxImage
    rw [rxRead fr]
  rw [firstPool,firstPool,eq]

private theorem beforeStore (m : Ram) {a off bits : Nat} (v : BitVec bits)
    (bound : a + off + bits/8 ≤ 2^64) :
    Frame (fun p => p.toNat < a) m (memStore m (BitVec.ofNat 64 (a+off)) v) := by
  intro p hp
  apply memStore_getElem?_of_ne
  intro j hj eq
  rw [← BitVec.ofNat_add,addr_eq,addr_nat (by omega)] at eq
  omega

theorem rxEarlier (m : Ram) (k : Nat) :
    Frame (fun p => p.toNat < NetRun.rxEntry k) m (NetRun.rxStored m k k) := by
  have bound := (NetRun.rx_bound k).2
  have fit : enaRxSqBase + enaRingPageSize < 2^64 := by decide
  unfold NetRun.rxStored
  dsimp only
  refine Frame.trans ?_ (beforeStore (off := 3) _ _ (by omega))
  refine Frame.trans ?_ (beforeStore (off := 12) _ _ (by omega))
  refine Frame.trans ?_ (beforeStore (off := 8) _ _ (by omega))
  refine Frame.trans ?_ (beforeStore (off := 4) _ _ (by omega))
  exact beforeStore (off := 0) _ _ (by omega)

theorem RxEntries.extend (h : RxEntries m k) (hk : k < 32) (back : FlowCert.DmaBacked m) :
    RxEntries (NetRun.rxStored m k k) (k+1) := by
  intro j hj
  by_cases last : j = k
  · subst j
    have rd := NetRun.rx_reposted m k k (fun i hi => back _ (rxByte k i hi).dma)
    have desc := NetRun.rx_fields m k k hk
    exact ⟨NetRun.rxBytes m k k,rd,desc⟩
  · have eq : readBytes (NetRun.rxStored m k k) (NetRun.rxEntry j) 16 =
        readBytes m (NetRun.rxEntry j) 16 := by
      apply Service.read_agree
      intro i hi
      apply rxEarlier
      have fit : enaRxSqBase + enaRingPageSize < 2^64 := by decide
      have bound := (NetRun.rx_bound j).2
      rw [addr_nat (by omega)]
      unfold NetRun.rxEntry
      rw [Nat.mod_eq_of_lt (by omega : j < 256),Nat.mod_eq_of_lt (by omega : k < 256)]
      omega
    rw [eq]
    exact h j (by omega)

theorem rx_bar (m : Ram) (v : BitVec 32) :
    Frame RxRing m (store m Reg.rxSqDb v) := by
  intro p hp
  change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hp
  apply memStore_getElem?_of_ne
  intro i hi eq
  rw [← BitVec.ofNat_add,addr_eq] at eq
  change (BitVec.ofNat 64 (0xa8001044 + i)).toNat = p.toNat at eq
  rw [addr_nat (by omega)] at eq
  omega

theorem rx_ack (s : Kernel.Proofs.Checked.Ena.Step cfg m) :
    Frame RxRing s.ram (setReg s Reg.rxSqDb sentinel.toNat).ram := by
  rw [(Service.Shadow.write s (off := Reg.rxSqDb) (by decide) sentinel.toNat).2,Service.bar_base]
  refine Frame.block _ _ _ _ (by decide) ?_
  intro p hp
  change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hp
  left
  change p.toNat < 0xa8001044
  omega

theorem rx_handle (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (empty : RxEmpty s.nic) (active : s.nic.resetting = false) (_rss : s.nic.ctrl.rss = true)
    (entries : RxEntries s.ram 32) :
    let t := setReg s Reg.rxSqDb sentinel.toNat
    handle s ⟨Reg.rxSqDb,32⟩ = withCtrl (withQueue t false {firstRx with posted := 32})
      {s.nic.ctrl with rxPool := firstPool s.ram} := by
  let t := setReg s Reg.rxSqDb sentinel.toNat
  have nic : t.nic = s.nic :=
    (Service.Shadow.write s (off := Reg.rxSqDb) (by decide) sentinel.toNat).1
  have select : handle s ⟨Reg.rxSqDb,32⟩ = ioNotify t false 32 := by
    have clean : t.nic.resetting = false := nic ▸ active
    change (if t.nic.resetting then t else ioNotify t false 32) = _
    rw [clean]
    rfl
  have frame : Frame RxRing s.ram t.ram := rx_ack s
  dsimp only
  rw [select,rx_post t dma (nic ▸ empty) (entries.frame frame),poolFrame frame,nic]

theorem RxEmpty.programmed {d : Ena.Device} (h : RxEmpty d) : RxPost.Programmed d := by
  refine ⟨?_,?_⟩
  · rw [h.pool]
    intro _ _ mem
    contradiction
  · intro q eq
    obtain rfl := Option.some.inj (h.queue.symm.trans eq)
    exact ⟨rfl,rfl⟩

theorem RxEntries.programmed {d : Ena.Device} (h : RxEntries m 32)
    (pool : d.ctrl.rxPool = firstPool m) (queue : d.rx = some {firstRx with posted := 32}) :
    RxPost.Programmed d := by
  refine ⟨pool.symm ▸ h.wires,?_⟩
  intro q eq
  obtain rfl := Option.some.inj (queue.symm.trans eq)
  exact ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.NicBar
