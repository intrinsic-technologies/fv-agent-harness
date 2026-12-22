import Harness.Proofs.ProcessTransportStore

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

variable {u : X86.State σ} {i j k n lo hi : Nat} {bp : Word} {v : BitVec n}

def localAt (bp : Word) (offset : Nat) := bp + (-BitVec.ofNat 64 offset)

abbrev LocalSlot (off width : Nat) : Prop :=
  (off = 52 ∧ width = 4) ∨ (off ∈ [48,64,72,80] ∧ width = 8)

structure Locals (s : X86.State σ) (bp : Word) : Prop where
  low : Binary.floor + 80 ≤ bp.toNat
  access : ∀ off width, LocalSlot off width → 40 + width ≤ off → off ≤ 80 →
    DataWritable s (localAt bp off) width ∧ DataReadable s (localAt bp off) width

theorem Locals.move (h : Locals s bp) (ch : Binary.Change s t lo hi) : Locals t bp :=
  ⟨h.low,fun off n sz lo hi => ⟨ch.write (h.access off n sz lo hi).1,
    ch.read (h.access off n sz lo hi).2⟩⟩

theorem Locals.addr (h : Locals s bp) {off : Nat} (small : off ≤ 80) :
    (localAt bp off).toNat + off = bp.toNat := by
  have room := h.low
  have val : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [localAt,← BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le (by
    change (BitVec.ofNat 64 off).toNat ≤ bp.toNat
    omega),val]
  omega

structure Spill (s t : X86.State σ) (j : Nat) (bp : Word) (off : Nat)
    {n : Nat} (v : BitVec n) : Prop where
  atNext : At t j
  store : PacketStore s t j (localAt bp off) v
  space : Locals t bp
  bounds : off ≤ 80 ∧ 40 + n/8 ≤ off
  value : memLoad t.external (localAt bp off) n = v
  delta : Binary.Change s t (bp.toNat-80) (bp.toNat-40)

variable [Separate σ]

theorem Spill.other (h : Spill s t j bp k v) (off m : Nat)
    (within : off ≤ 80 := by decide) (lower : m/8 ≤ off := by decide)
    (away : k + m/8 ≤ off ∨ off + n/8 ≤ k := by decide) :
    memLoad t.external (localAt bp off) m = memLoad s.external (localAt bp off) m := by
  have a := h.space.addr h.bounds.1
  have b := h.space.addr within
  have big := bp.isLt
  rcases away with before|after
  · exact loadBefore h.store.change _ _ (by omega) (Nat.le_of_lt (localAt bp k).isLt)
  · exact Http.Cpu.loadAbove h.store.change _ _ (by omega) (by omega)

theorem Locals.spill {op : ToolsArgs.Instruction σ} (space : Locals s bp) (p : At s i)
    (next off : Nat) (val : BitVec n)
    (pin : Slice ServiceElf.image op.off op.raw) (pre :
      DataWritable s (localAt bp off) (n/8) → op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨(Operand.mem (localAt bp off) : Operand n),val⟩])
    (size : n = 32 ∨ n = 64 := by decide)
    (low : 40 + n/8 ≤ off := by decide) (high : off ≤ 80 := by decide)
    (code : op.off = i := by rfl) (small : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt next) := by decide)
    (slot : LocalSlot off (n/8) := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, Spill s t next bp off val := by
  have w := (space.access off (n/8) slot low high).1
  have addr := space.addr high
  have room := space.low
  have text : Launch.Machine.textEnd ≤ (localAt bp off).toNat :=
    Nat.le_trans (by decide : Launch.Machine.textEnd ≤ Binary.floor) (by omega)
  obtain ⟨t,pt,st⟩ := packetStore (op := op) p next _ val w text pin (pre w) dst put code small safe site
  exact ⟨t,pt,st,space.move st.change,⟨high,low⟩,readBack st.toPutBlock (by omega) (by omega),
    st.change.expand (by omega) (by omega)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
