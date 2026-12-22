import Harness.Proofs.ProcessTransportControl
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.Fixture
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {lo hi : Nat}
    {cfg : FilterConfig} {h : Stamp}

theorem GlobalAccess.txSpace (g : GlobalAccess s) : TxSpace s := by
  intro i n le
  exact g.write ((show NetRange txf 1514 by decide).part le)

theorem StampAt.keep (v : StampAt s h) (d : Binary.Change s t lo hi)
    (low : txf.toNat ≤ lo) (high : hi ≤ txf.toNat+1514) : StampAt t h := by
  have ch := d.expand low high
  have len := loadBefore ch rcvLength 64 (by decide) (by decide)
  exact ⟨(loadBefore ch localPort 16 (by decide) (by decide)).trans v.port,
    (loadBefore ch txCounter 64 (by decide) (by decide)).trans v.id,
    by rw [Http.Cpu.loadAbove ch rcvNext 32 (by decide) (by decide)]; exact v.ack,
    by rw [len]; exact v.size,by rw [len]; exact v.window⟩

def numberFields (cfg : FilterConfig) (h : Stamp) :=
  be16 cfg.providerPort.toNat ++ be32 h.seq ++ be32 h.ack

def controlFields (h : Stamp) :=
  [h.offset,h.flags] ++ (be16 h.window.toNat ++ [0,0,0,0]) ++ h.options

variable [Separate σ]

theorem writeNumbers (p : At s 0x563) (access : GlobalAccess s)
    (localSpace : Locals s (gpr s 5)) (route : SendRoute s cfg) (stamp : StampAt s h)
    (seq : memLoad s.external (localAt (gpr s 5) 52) 32 = BitVec.ofNat 32 h.seq)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64) :
    ∃ t, At t 0x5ce ∧ Keep s t [1,2,7] ∧
      Placed s t (txf+36) (numberFields cfg h) := by
  obtain ⟨a,pa,wa,ka⟩ := destinationPort p access.txSpace route (access.read (by decide))
  have bp := ka 5 (by decide)
  have room := localSpace.move wa.delta
  have read : DataReadable a (localAt (gpr a 5) 52) 4 := by
    rw [bp]
    exact (room.access 52 4 (by decide) (by decide) (by decide)).2
  have saved : memLoad a.external (localAt (gpr a 5) 52) 32 = BitVec.ofNat 32 h.seq := by
    rw [bp]
    have bound := room.addr (off := 52) (by decide)
    have low := room.low
    have small := (gpr s 5).isLt
    have : (txf+36).toNat + 2 ≤ Binary.floor := by decide
    exact (Http.Cpu.loadAbove wa.delta (localAt (gpr s 5) 52) 32 (by
      change (txf+36).toNat + 2 ≤ _
      omega) (by omega)).trans seq
  obtain ⟨b,pb,wb,kb⟩ := writeSequence (h := h) pa (access.txSpace.move wa.delta) read saved
  have both := wa.append wb (by change (txf+38).toNat = (txf+36).toNat + 2; decide)
  have next := stamp.keep both.delta (by decide) (by
    change (txf+36).toNat + 6 ≤ _
    decide)
  have fb : dword b 13 = h.flags.toBitVec.setWidth 32 := by
    unfold dword
    rw [kb 13 (by decide),ka 13 (by decide),flags]
    exact CoreTransfer.low32 _
  have g := access.keep both.delta
  obtain ⟨t,pt,wt,kt⟩ := writeAck (h := h) pb g.txSpace (g.read (by decide)) fb next.ack
  refine ⟨t,pt,?_,both.append wt (by change (txf+42).toNat = (txf+36).toNat + 6; decide)⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([1,2,7] : List Reg) →
      i ∉ ([1,7] : List Reg) ∧ i ∉ ([1,2] : List Reg) ∧ i ∉ ([1] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := ok j free
  rw [kt j x,kb j y,ka j z]

theorem writeControls (p : At s 0x5ce) (access : GlobalAccess s)
    (room : Locals s (gpr s 5)) (stamp : StampAt s h)
    (header : memLoad s.external (localAt (gpr s 5) 80) 64 = twice (synMask h.flags) + 20)
    (flags : gpr s 13 = (h.flags.toBitVec.setWidth 32).setWidth 64)
    (option : gpr s 3 = synMask h.flags) :
    ∃ t, At t 0x61e ∧ Keep s t [1,7] ∧ Placed s t (txf+46) (controlFields h) := by
  obtain ⟨a,pa,ka,wa⟩ := writeControl (h := h) p access.txSpace
    (room.access 80 8 (by decide) (by decide) (by decide)).2 header flags
  have ga := access.keep wa.delta
  have next := stamp.keep wa.delta (by decide) (by change (txf+46).toNat + 2 ≤ _; decide)
  obtain ⟨b,pb,kb,wb⟩ := writeWindow (h := h) pa ga.txSpace (ga.read (by decide)) next.size next.window
  have both := wa.append wb (by change (txf+48).toNat = (txf+46).toNat + 2; decide)
  have opt : gpr b 3 = synMask h.flags := by rw [kb 3 (by decide),ka 3 (by decide),option]
  obtain ⟨t,pt,gt,wt⟩ := writeOptions (h := h) pb (access.txSpace.move both.delta) opt
  refine ⟨t,pt,?_,both.append wt (by change (txf+54).toNat = (txf+46).toNat + 8; decide)⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([1,7] : List Reg) → i ∉ ([1] : List Reg) := by decide
  rw [gt,kb j free,ka j (ok j free)]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
