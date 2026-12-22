import Harness.Proofs.ServiceHistoryDeliveryTag

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}
variable {acc todo : List Item} {it : Item} {call : Call} {ch : UInt8}

omit [Bindings] in
theorem shifted (v : Nat) (z : UInt8) (k : Nat) (bound : v < 2^k) (room : k ≤ 24) :
    (word32 v ||| word32 z.toNat <<< k) = word32 (v + z.toNat * 2^k) := by
  have fit : z.toNat < 256 := z.toNat_lt
  have lim : 2^k ≤ 2^24 := Nat.pow_le_pow_right (by decide) room
  have mul := Nat.mul_le_mul_left z.toNat lim
  have ok : z.toNat <<< k < 2^32 := by rw [Nat.shiftLeft_eq]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,natWord32 (by omega),natWord32 (by omega),
    Nat.mod_eq_of_lt ok,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt bound,Nat.shiftLeft_eq,
    Nat.add_comm,natWord32 (by omega),Nat.add_comm]

structure Reading (s t : X86.State σ) (m : σ) (pc i k value : Nat) (x y z : Word) (n : Nat) : Prop
    extends Guarded .receive code s t pc where
  mem : t.external = m
  ptr : gpr t 0 = x
  start : gpr t 3 = y
  stride : gpr t 14 = z
  batch : gpr t 12 = batchPtr
  size : gpr t 15 = word n
  cursor : dword t 2 = word32 i
  count : gpr t 1 = word k
  total : dword t 13 = word32 value
  wide13 : gpr t 13 = (dword t 13).setWidth 64

variable {value : Nat} {z : Word}

theorem Reading.step (h : Reading s t m 0x2e1a i k value x y z n)
    (byte : memLoad m (bump batchPtr i) 8 = ch.toBitVec)
    (small : i < 0x100000) (bound : value < 2^k)
    (room : k ≤ 24 := by decide)
    (shift : shiftCount 32 ((word k).setWidth 8) = k := by decide)
    (site : (if !(word (k+8) == 0x20) then 0x2e1a else 0x2e32) = j := by decide) :
    ∃ u, Reading s u m j (i+1) (k+8) (value + ch.toNat * 2^k) x y z n := by
  obtain ⟨a,pa,ga⟩ := at2e1a h.toSite.start
  have ha := h.toGuarded.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc : gpr a 6 + (gpr a 12 <<< (0 : Nat)) + 0 = bump batchPtr i := by
    rw [ga,h.cursor,widen32 (by omega)]
    change word i + (gpr t 12 <<< (0 : Nat)) + 0 = _
    rw [h.batch,batchOffset]
  obtain ⟨b,pb,gb⟩ := at2e1c pa (by rw [loc]; exact batchRead ha.toWork small)
  obtain ⟨c,pc,gc⟩ := at2e21 pb
  obtain ⟨d,pd,gd⟩ := at2e23 pc
  obtain ⟨e,pe,ge⟩ := at2e26 pd
  obtain ⟨f,pf,gf⟩ := at2e2a pe
  obtain ⟨g,pg,gg,fg⟩ := at2e2c pf
  obtain ⟨u,pu,gu⟩ := at2e30 pg
  have count : gpr f 1 = word (k+8) := by
    rw [gf,ge,gd,gc,gb,ga]
    change gpr t 1 + 8 = _
    rw [h.count]; exact plusWord k 8
  rw [fg,count,site] at pu
  have hu := h.toGuarded.move pu (by rw [gu,gg,gf,ge,gd,gc,gb,ga]; rfl)
    (by rw [gu,gg,gf,ge,gd,gc,gb,ga]; rfl)
  have val : dword b 6 = word32 ch.toNat := by
    rw [dword,gb,loc,pa.mem,h.mem,byte,byteValue]; exact narrowWord _
  have sh : shiftCount 32 (octet b 1) = k := by
    rw [octet,gb,ga]; change shiftCount 32 ((gpr t 1).setWidth 8) = _
    rw [h.count,shift]
  have add : dword c 6 = word32 ch.toNat <<< k := by
    rw [dword,gc,val,sh]; exact low32 _
  have old : dword c 13 = word32 value := by rw [dword,gc,gb,ga]; exact h.total
  have pos : dword e 2 = word32 i := by rw [dword,ge,gd,gc,gb,ga]; exact h.cursor
  refine ⟨u,hu,pu.mem.trans h.mem,?_,?_,?_,?_,?_,?_,by rw [gu,gg,count],?_,?_⟩
  · rw [gu,gg,gf,ge,gd,gc,gb,ga]; exact h.ptr
  · rw [gu,gg,gf,ge,gd,gc,gb,ga]; exact h.start
  · rw [gu,gg,gf,ge,gd,gc,gb,ga]; exact h.stride
  · rw [gu,gg,gf,ge,gd,gc,gb,ga]; exact h.batch
  · rw [gu,gg,gf,ge,gd,gc,gb,ga]; exact h.size
  · rw [dword,gu,gg,gf,pos,inc32]; exact low32 _
  · rw [dword,gu,gg,gf,ge,gd,old,add,shifted value ch k bound room]
    exact low32 _
  rw [dword,gu,gg,gf,ge,gd]
  change (dword c 13 ||| dword c 6).setWidth 64 = (((dword c 13 ||| dword c 6).setWidth 64).setWidth 32).setWidth 64
  rw [low32]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
