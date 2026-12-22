import Harness.Proofs.ProcessHighDeliverProtectedItems
import Harness.Proofs.ProcessHighDeliverProtectedSitesFrom2d98

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn)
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

structure ProtectedReading (s t : X86.State σ) (m : σ) (pc i k value : Nat) (x y z : Word) (n : Nat) : Prop
    extends ProtectedGuarded .receive code s t pc where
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

theorem ProtectedReading.step (h : ProtectedReading s t m 0x2e1a i k value x y z n)
    (byte : memLoad m (bump batchPtr i) 8 = ch.toBitVec)
    (small : i < 0x100000) (bound : value < 2^k)
    (room : k ≤ 24 := by decide)
    (shift : shiftCount 32 ((word k).setWidth 8) = k := by decide)
    (site : (if !(word (k+8) == 0x20) then 0x2e1a else 0x2e32) = j := by decide) :
    ∃ u, ProtectedReading s u m j (i+1) (k+8) (value + ch.toNat * 2^k) x y z n := by
  obtain ⟨a,pa,ga⟩ := step2e1a (PrivateCursor.start h.toSite)
  have ha := h.toProtectedGuarded.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have loc : gpr a 6 + (gpr a 12 <<< (0 : Nat)) + 0 = bump batchPtr i := by
    rw [ga,h.cursor,widen32 (by omega)]
    change word i + (gpr t 12 <<< (0 : Nat)) + 0 = _
    rw [h.batch,batchOffset]
  obtain ⟨b,pb,gb⟩ := step2e1c pa (by rw [loc]; exact batchRead ha.toWork small)
  obtain ⟨c,pc,gc⟩ := step2e21 pb
  obtain ⟨d,pd,gd⟩ := step2e23 pc
  obtain ⟨e,pe,ge⟩ := step2e26 pd
  obtain ⟨f,pf,gf⟩ := step2e2a pe
  obtain ⟨g,pg,gg,fg⟩ := step2e2c pf
  obtain ⟨u,pu,gu⟩ := step2e30 pg
  have count : gpr f 1 = word (k+8) := by
    rw [gf,ge,gd,gc,gb,ga]
    change gpr t 1 + 8 = _
    rw [h.count]; exact plusWord k 8
  rw [fg,count,site] at pu
  have hu := h.toProtectedGuarded.move pu (by rw [gu,gg,gf,ge,gd,gc,gb,ga]; rfl)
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

theorem certFourBytes (h : ProtectedReading s t m 0x2e1a i 0 0 x y z n)
    (input : Resident m (bump batchPtr i) (le32 k ++ bs))
    (limit : i + 4 ≤ 0x100000) (small : k < 2^32) :
    ∃ u, ProtectedReading s u m 0x2e32 (i+4) 32 k x y z n := by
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
  change ProtectedReading s u m 0x2e32 (i+4) 32
    (0 + p.toNat*2^0 + q.toNat*2^8 + r.toNat*2^16 + v.toNat*2^24) x y z n at hu
  rw [eq] at hu
  exact ⟨u,hu⟩

structure ProtectedMarked (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (it : Item) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t 0x2dfe where
  frame : PayloadFrame s t.external state raw pair items acc it todo fresh
  pos : gpr t 3 = word (lengthPos acc it)
  batch : gpr t 12 = batchPtr
  base : gpr t 2 = 0x1004666b0
  size : gpr t 15 = word pair.1.length
  stride : gpr t 1 = word (16*acc.length)

theorem certMessage (h : ProtectedTagged s t state raw pair items acc (.message bs) todo fresh) :
    ProtectedMarked s t state raw pair items acc (.message bs) todo fresh := by
  refine ⟨h.toProtectedGuarded,⟨h.cur.fixed,h.cur.parts,h.cur.seen,h.cur.previous,?_,h.cur.index,
    ⟨h.cur.item.index,h.cur.kind,fun _ bad => by cases bad⟩⟩,h.next,h.batch,h.base,h.size,h.stride⟩
  rw [commands,List.filterMap_append]
  change Count s t.external (commands acc ++ []).length
  rw [List.append_nil]; exact h.cur.count

theorem certLength (h : ProtectedMarked s t state raw pair items acc it todo fresh) :
    ∃ u, ProtectedReading s u t.external 0x2e32 (payloadPos acc it) 32 (payload it).length
      (actionPtr acc.length) (word (lengthPos acc it)) (word (16*acc.length)) pair.1.length := by
  have lim := h.frame.item.limit
  have room := h.frame.item.room
  unfold payloadPos at room
  obtain ⟨a,pa,ga⟩ := step2dfe (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2e01 pa
  obtain ⟨c,pc,gc,fc⟩ := step2e03 pb
  obtain ⟨d,pd,gd⟩ := step2e06 pc
  have n : dword a 0 = word32 pair.1.length := by rw [dword,ga,dword,h.size,narrowWord]; exact low32 _
  have p : dword a 3 = word32 (lengthPos acc it) := by
    rw [dword,ga]; change (gpr t 3).setWidth 32 = _; rw [h.pos,narrowWord]
  have remain : dword b 0 = word32 (pair.1.length - lengthPos acc it) := by
    rw [dword,gb,n,p,diff32 (by omega)]; exact low32 _
  rw [fc,remain,natWord32 (by omega),decide_eq_false (by omega)] at pd
  obtain ⟨e,pe,ge⟩ := step2e0c pd
  obtain ⟨f,pf,gf⟩ := step2e0f pe
  obtain ⟨g,pg,gg⟩ := step2e13 pf
  obtain ⟨q,pq,gq⟩ := step2e15 pg
  obtain ⟨r,pr,gr⟩ := step2e17 pq
  have hr := h.toProtectedGuarded.move pr (by rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; rfl)
    (by rw [gr,gq,gg,gf,ge,gd,gc,gb,ga]; rfl)
  have init : ProtectedReading s r t.external 0x2e1a (lengthPos acc it) 0 0 (actionPtr acc.length)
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
  exact certFourBytes init h.frame.item.encodedBody (by omega) (by omega)

structure ProtectedPayload (s t : X86.State σ) (pc : Nat) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (it : Item) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t pc where
  frame : PayloadFrame s t.external state raw pair items acc it todo fresh
  pos : gpr t 3 = word (payloadPos acc it)
  batch : gpr t 12 = batchPtr
  len : gpr t 13 = word (payload it).length
  size : gpr t 15 = word pair.1.length
  stride : gpr t 14 = word (16*acc.length)

theorem certBounds (h : ProtectedMarked s t state raw pair items acc it todo fresh) :
    ∃ u, ProtectedPayload s u 0x2e46 state raw pair items acc it todo fresh ∧ gpr u 0 = actionPtr acc.length := by
  have item := h.frame.item
  have lim := item.limit
  have room := item.room
  have bound : payloadPos acc it = lengthPos acc it + 4 := rfl
  obtain ⟨q,hq⟩ := certLength h
  obtain ⟨a,pa,ga⟩ := step2e32 (PrivateCursor.start hq.toSite)
  obtain ⟨b,pb,gb⟩ := step2e35 pa
  obtain ⟨c,pc,gc⟩ := step2e38 pb
  obtain ⟨d,pd,gd⟩ := step2e3a pc
  obtain ⟨e,pe,ge,fe⟩ := step2e3e pd
  obtain ⟨u,pu,gu⟩ := step2e40 pe
  have pos : gpr a 3 = word (payloadPos acc it) := by
    rw [ga,dword,hq.start,narrowWord]
    change ((word32 (lengthPos acc it) + Controller.word32 4).setWidth 64) = _
    rw [plus32,widen32 (by omega)]
    rfl
  have full : dword b 1 = word32 pair.1.length := by
    have size : dword a 15 = word32 pair.1.length := by
      rw [dword,ga]; change (gpr q 15).setWidth 32 = _; rw [hq.size,narrowWord]
    rw [dword,gb,size]; exact low32 _
  have remain : dword d 1 = word32 (pair.1.length - payloadPos acc it) := by
    have p : dword b 3 = word32 (payloadPos acc it) := by
      rw [dword,gb]; change (gpr a 3).setWidth 32 = _; rw [pos,narrowWord]
    rw [dword,gd,gc,full,p,diff32 (by omega)]; exact low32 _
  have num : gpr q 13 = word (payload it).length := by
    have high := hq.total
    have old : gpr q 13 = (dword q 13).setWidth 64 := by
      exact hq.wide13
    rw [old,high,widen32 (by omega)]
  have m : dword d 2 = (word (payload it).length + 0xffffffffffffffff).setWidth 32 := by
    have len : gpr c 13 = word (payload it).length := by rw [gc,gb,ga]; exact num
    rw [dword,gd,len]; exact low32 _
  have safe := (addedGuard (n := (payload it).length) (k := pair.1.length - payloadPos acc it)
    (by omega) (by omega)).mpr ⟨(payValid item.ok).1.1,by omega⟩
  rw [fe,m,remain,natWord32 (by omega),decide_eq_true safe] at pu
  have hu := hq.toProtectedGuarded.move pu (by rw [gu,ge,gd,gc,gb,ga]; rfl) (by rw [gu,ge,gd,gc,gb,ga]; rfl)
  refine ⟨u,⟨hu,(pu.mem.trans hq.mem).symm ▸ h.frame,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [gu,ge,gd,gc,gb]; exact pos
  · rw [gu,ge,gd,gc,gb,ga]; exact hq.batch
  · rw [gu,ge,gd,gc,gb,ga]; exact num
  · rw [gu,ge,gd,gc,gb,ga]; exact hq.size
  · rw [gu,ge,gd,gc,gb,ga]; exact hq.stride
  rw [gu,ge,gd,gc,gb,ga]; exact hq.ptr

theorem ProtectedPayload.same (h : ProtectedPayload s t pc state raw pair items acc it todo fresh)
    (go : PrivateCursor code t u j) (g : gpr u = gpr t) : ProtectedPayload s u j state raw pair items acc it todo fresh :=
  ⟨h.toProtectedGuarded.same go g,go.mem.symm ▸ h.frame,by rw [g,h.pos],by rw [g,h.batch],
    by rw [g,h.len],by rw [g,h.size],by rw [g,h.stride]⟩

theorem certArgLimit (h : ProtectedPayload s t 0x2e46 state raw pair items acc it todo fresh)
    (ptr : gpr t 0 = actionPtr acc.length) :
    ∃ u, ProtectedPayload s u 0x2e58 state raw pair items acc it todo fresh := by
  have idx := h.frame.item.index
  have pos := actionAddr acc.length idx
  obtain ⟨a,pa,ga,fa⟩ := step2e46 (PrivateCursor.start h.toSite)
    (by rw [noOffset,ptr]; exact h.saved.live.read (.inl (.inl (by omega))))
  obtain ⟨b,pb,gb⟩ := step2e49 pa
  have tagHi := tagBound it
  rw [fa,noOffset,ptr,h.frame.link.kind,natWord32 (by omega)] at pb
  by_cases call : tag it ≤ 6
  case neg =>
    rw [decide_eq_false call] at pb
    exact ⟨b,h.same pb (gb.trans ga)⟩
  rw [decide_eq_true call] at pb
  obtain ⟨c,pc,gc,fc⟩ := step2e4b pb
  obtain ⟨u,pu,gu⟩ := step2e52 pc
  have ok := (payValid h.frame.item.ok).2.2 call
  rw [fc,dword,gb,ga,h.len,narrowWord,natWord32 (by omega),decide_eq_true ok] at pu
  exact ⟨u,h.same pu (by rw [gu,gc,gb,ga])⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
