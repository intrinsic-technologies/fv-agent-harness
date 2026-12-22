import Harness.Proofs.ServiceHistoryDeliveryRead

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

variable {z : Word}

theorem fourBytes (h : Reading s t m 0x2e1a i 0 0 x y z n)
    (input : Resident m (bump batchPtr i) (le32 k ++ bs))
    (limit : i + 4 ≤ 0x100000) (small : k < 2^32) :
    ∃ u, Reading s u m 0x2e32 (i+4) 32 k x y z n := by
  let p := k.toUInt8
  let q := (k/256).toUInt8
  let r := (k/65536).toUInt8
  let v := (k/16777216).toUInt8
  have hp := p.toNat_lt
  have hq := q.toNat_lt
  have hr := r.toNat_lt
  have h0 : memLoad m (bump batchPtr i) 8 = p.toBitVec := by
    have val := resident8 input 0 (by simp [le32]); rw [bump_zero] at val; exact val
  have h1 : memLoad m (bump batchPtr (i+1)) 8 = q.toBitVec := by
    rw [bump_add]; exact resident8 input 1 (by simp [le32])
  have h2 : memLoad m (bump batchPtr (i+2)) 8 = r.toBitVec := by
    rw [bump_add]; exact resident8 input 2 (by simp [le32])
  have h3 : memLoad m (bump batchPtr (i+3)) 8 = v.toBitVec := by
    rw [bump_add]; exact resident8 input 3 (by simp [le32])
  obtain ⟨a,ha⟩ := h.step (j := 0x2e1a) h0 (by omega) (by decide)
  obtain ⟨b,hb⟩ := ha.step (j := 0x2e1a) h1 (by omega) (by omega)
  obtain ⟨c,hc⟩ := hb.step (j := 0x2e1a) h2 (by omega) (by omega)
  obtain ⟨u,hu⟩ := hc.step (j := 0x2e32) h3 (by omega) (by omega)
  have eq : 0 + p.toNat*2^0 + q.toNat*2^8 + r.toNat*2^16 + v.toNat*2^24 = k := by
    rw [Nat.zero_add,Nat.pow_zero,Nat.mul_one]; exact le32_exact small
  change Reading s u m 0x2e32 (i+4) 32
    (0 + p.toNat*2^0 + q.toNat*2^8 + r.toNat*2^16 + v.toNat*2^24) x y z n at hu
  rw [eq] at hu
  exact ⟨u,hu⟩

structure PayloadFrame (s : X86.State σ) (m : σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (it : Item) (todo : List Item)
    (fresh : List Bytes) : Prop where
  fixed : Stable s m state raw pair items
  parts : items = acc ++ it :: todo
  seen : Seen m fresh
  previous : PrefixAt m acc fresh.length
  count : Count s m (commands (acc ++ [it])).length
  index : Cell s m 13 (word acc.length)
  link : Link m acc.length fresh.length it

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem PayloadFrame.item (h : PayloadFrame s m state raw pair items acc it todo fresh) :
    AtItem m pair items acc it todo := ⟨h.parts,h.fixed.wire,h.fixed.valid,h.fixed.bytes⟩

structure Marked (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (it : Item) (todo : List Item)
    (fresh : List Bytes) : Prop extends Guarded .receive code s t 0x2dfe where
  frame : PayloadFrame s t.external state raw pair items acc it todo fresh
  pos : gpr t 3 = word (lengthPos acc it)
  batch : gpr t 12 = batchPtr
  base : gpr t 2 = 0x1004666b0
  size : gpr t 15 = word pair.1.length
  stride : gpr t 1 = word (16*acc.length)

theorem message (h : Tagged s t state raw pair items acc (.message bs) todo fresh) :
    Marked s t state raw pair items acc (.message bs) todo fresh := by
  refine ⟨h.toGuarded,⟨h.cur.fixed,h.cur.parts,h.cur.seen,h.cur.previous,?_,h.cur.index,
    ⟨h.cur.item.index,h.cur.kind,fun _ bad => by cases bad⟩⟩,h.next,h.batch,h.base,h.size,h.stride⟩
  rw [commands,List.filterMap_append]
  change Count s t.external (commands acc ++ []).length
  rw [List.append_nil]; exact h.cur.count

theorem length (h : Marked s t state raw pair items acc it todo fresh) :
    ∃ u, Reading s u t.external 0x2e32 (payloadPos acc it) 32 (payload it).length
      (actionPtr acc.length) (word (lengthPos acc it)) (word (16*acc.length)) pair.1.length := by
  have lim := h.frame.item.limit
  have room := h.frame.item.room
  unfold payloadPos at room
  obtain ⟨a,pa,ga⟩ := at2dfe h.toSite.start
  obtain ⟨b,pb,gb⟩ := at2e01 pa
  obtain ⟨c,pc,gc,fc⟩ := at2e03 pb
  obtain ⟨d,pd,gd⟩ := at2e06 pc
  have n : dword a 0 = word32 pair.1.length := by rw [dword,ga,dword,h.size,narrowWord]; exact low32 _
  have p : dword a 3 = word32 (lengthPos acc it) := by
    rw [dword,ga]; change (gpr t 3).setWidth 32 = _; rw [h.pos,narrowWord]
  have remain : dword b 0 = word32 (pair.1.length - lengthPos acc it) := by
    rw [dword,gb,n,p,diff32 (by omega)]; exact low32 _
  rw [fc,remain,natWord32 (by omega),decide_eq_false (by omega)] at pd
  obtain ⟨e,pe,ge⟩ := at2e0c pd
  obtain ⟨f,pf,gf⟩ := at2e0f pe
  obtain ⟨g,pg,gg⟩ := at2e13 pf
  obtain ⟨q,pq,gq⟩ := at2e15 pg
  obtain ⟨r,pr,gr⟩ := at2e17 pq
  have hr := h.toGuarded.move pr (by rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; rfl)
    (by rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; rfl)
  have init : Reading s r t.external 0x2e1a (lengthPos acc it) 0 0 (actionPtr acc.length)
      (word (lengthPos acc it)) (word (16*acc.length)) pair.1.length := by
    refine ⟨hr,pr.mem,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]
      change gpr t 2 + (gpr t 1 <<< (0 : Nat)) + 0 = _
      rw [noOffset,BitVec.shiftLeft_zero,h.stride,h.base]; rfl
    · rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; exact h.pos
    · rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; exact h.stride
    · rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; exact h.batch
    · rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; exact h.size
    · have pos : dword g 3 = word32 (lengthPos acc it) := by rw [dword,gg,gf,ge,gd,gc,gb]; exact p
      rw [dword,gr,gq,pos]; exact low32 _
    · rw [gr,gq,gg,BitVec.xor_self]; rfl
    · rw [dword,gr,BitVec.xor_self]; rfl
    rw [dword,gr,BitVec.xor_self]; rfl
  exact fourBytes init h.frame.item.encodedBody (by omega) (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery
