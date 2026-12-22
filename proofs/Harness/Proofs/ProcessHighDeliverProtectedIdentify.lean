import Harness.Proofs.ProcessHighDeliverProtectedItems
import Harness.Proofs.ProcessHighDeliverProtectedSitesFrom2ccd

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

structure ProtectedIDAt (s t : X86.State σ) (pc : Nat) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (call : Call) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t pc where
  check : Checking s t.external state raw pair items acc call todo fresh
  start : gpr t 13 = word (idStart acc)
  ptr : gpr t 14 = idSource acc
  byte : octet t 8 = BitVec.ofNat 8 call.id.length
  len : gpr t 3 = word call.id.length
  batch : gpr t 12 = batchPtr
  index : gpr t 0 = word fresh.length

structure ProtectedHeaderID (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (call : Call) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t 0x2cd9 where
  cur : Current s t.external state raw pair items acc (.call call) todo fresh
  start : gpr t 13 = word (idStart acc)
  byte : octet t 8 = BitVec.ofNat 8 call.id.length
  len : gpr t 3 = word call.id.length
  batch : gpr t 12 = batchPtr
  stride : gpr t 1 = word (16*acc.length)

theorem certReadID (h : ProtectedTagged s t state raw pair items acc (.call call) todo fresh) :
    ∃ u, ProtectedHeaderID s u state raw pair items acc call todo fresh := by
  have item := h.cur.item
  have room := item.idRoom
  have small := item.limit
  have size : call.id.length ≤ 64 := item.idOk.1.2
  have idx : idStart acc = indexOf acc + 2 := rfl
  obtain ⟨a,pa,ga,fa⟩ := step2cb4 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2cb7 pa
  rw [fa,dword,dword,h.next,h.size,narrowWord,narrowWord,eq32 (by omega) (by omega),
    decide_eq_false (by omega)] at pb
  obtain ⟨c,pc,gc⟩ := step2cbd pb
  obtain ⟨d,pd,gd⟩ := step2cc1 pc
  have hd := h.toProtectedGuarded.move pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have start : gpr c 13 = word (idStart acc) := by
    rw [gc,dword,gb,ga,h.pos,narrowWord]
    change (word32 (indexOf acc) + Controller.word32 2).setWidth 64 = _
    rw [plus32,widen32 (by omega)]; rfl
  have p : dword c 3 = word32 (indexOf acc+1) := by
    rw [dword,gc,gb,ga]; change (gpr t 3).setWidth 32 = _; rw [h.next,narrowWord]
  have loc : gpr d 0 + (gpr d 12 <<< (0 : Nat)) + 0 = bump batchPtr (indexOf acc+1) := by
    have batch : gpr d 12 = batchPtr := by rw [gd,gc,gb,ga]; exact h.batch
    rw [batch,gd,p,widen32 (by omega)]; exact batchOffset _
  obtain ⟨e,pe,ge⟩ := step2cc3 pd (by rw [loc]; exact batchRead hd.toWork (by omega))
  obtain ⟨f,pf,gf⟩ := step2cc7 pe
  obtain ⟨g,pg,gg⟩ := step2cca pf
  obtain ⟨q,pq,gq⟩ := step2cce pg
  obtain ⟨r,pr,gr,fr⟩ := step2cd1 pq
  obtain ⟨u,pu,gu⟩ := step2cd3 pr
  have byte : octet f 8 = BitVec.ofNat 8 call.id.length := by
    rw [octet,gf,ge,loc,pd.mem,item.lenByte]; exact narrow _ _
  have total : dword g 0 = word32 pair.1.length := by
    rw [dword,gg,gf,ge,gd,gc,gb,ga]; change (gpr t 15).setWidth 32 = _
    rw [h.size,narrowWord]
  have offset : dword g 13 = word32 (idStart acc) := by
    rw [dword,gg,gf,ge,gd]; change (gpr c 13).setWidth 32 = _; rw [start,narrowWord]
  have remain : dword q 0 = word32 (pair.1.length - idStart acc) := by
    rw [dword,gq,total,offset,diff32 (by omega)]; exact low32 _
  have len : gpr g 3 = word call.id.length := by rw [gg,byte]; exact byteWide (by omega)
  have num : dword q 3 = word32 call.id.length := by
    rw [dword,gq]; change (gpr g 3).setWidth 32 = _; rw [len,narrowWord]
  rw [fr,remain,num,natWord32 (by omega),natWord32 (by omega),decide_eq_false (by omega)] at pu
  have hu := h.toProtectedGuarded.move pu (by rw [gu,gr,gq,gg,gf,ge,gd,gc,gb,ga]; rfl)
    (by rw [gu,gr,gq,gg,gf,ge,gd,gc,gb,ga]; rfl)
  refine ⟨u,hu,pu.mem.symm ▸ h.cur,?_,?_,?_,?_,?_⟩
  · rw [gu,gr,gq,gg,gf,ge,gd]; exact start
  · rw [octet,gu,gr,gq,gg]; exact byte
  · rw [gu,gr,gq]; exact len
  · rw [gu,gr,gq,gg,gf,ge,gd,gc,gb,ga]; exact h.batch
  rw [gu,gr,gq,gg,gf,ge,gd,gc,gb,ga]; exact h.stride

structure ProtectedForSearch (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (call : Call) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t 0x2d02 where
  check : Checking s t.external state raw pair items acc call todo fresh
  start : gpr t 13 = word (idStart acc)
  byte : octet t 8 = BitVec.ofNat 8 call.id.length
  len : gpr t 3 = word call.id.length
  batch : gpr t 12 = batchPtr
  count : gpr t 1 = word fresh.length

theorem certTableRoom [Separate σ] [StackModel σ] (h : ProtectedHeaderID s t state raw pair items acc call todo fresh) :
    (remember fresh call.id = none ∧ ProtectedReturns .receive s (close state)) ∨
      ∃ u, ProtectedForSearch s u state raw pair items acc call todo fresh := by
  obtain ⟨a,w⟩ := step2cd9 h.toSite (by rw [addr12 h.toWork]; exact slotWrite h.toWork 12)
  rw [addr12 h.toWork] at w
  obtain ⟨ha,stride,da⟩ := certPutCell h.toProtectedGuarded 12 w
  rw [h.stride] at stride
  have sp := depth h.toWork
  unfold Space at sp
  have cur := h.cur.scratch (da.widen (by unfold Scratch; intros; omega)) (depth h.toWork)
  obtain ⟨b,pb,gb⟩ := step2cdd (PrivateCursor.start ha.toSite)
  obtain ⟨c,pc,gc⟩ := step2ce0 pb
  obtain ⟨d,pd,gd,fd⟩ := step2ce2 pc
  obtain ⟨e,pe,ge⟩ := step2ce5 pd
  have n : dword c 1 = (word call.id.length + 0xffffffffffffffbf).setWidth 32 := by
    rw [dword,gc,gb,w.regs,h.len]; exact low32 _
  rw [fd,n,decide_eq_false (idFits cur.item.idOk.1)] at pe
  have he := ha.move pe (by rw [ge,gd,gc,gb]; rfl) (by rw [ge,gd,gc,gb]; rfl)
  obtain ⟨f,pf,gf⟩ := step2ceb pe (he.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨g,pg,gg⟩ := step2cf1 pf
  obtain ⟨q,pq,gq,fq⟩ := step2cf6 pg
  obtain ⟨u,pu,gu⟩ := step2cfc pq
  have bound := cur.seen.small
  have count : gpr g 1 = word fresh.length := by
    rw [gg,gf,pe.mem,cur.seen.count]; exact widen32 (by omega)
  have eq : dword g 1 = word32 fresh.length := by rw [dword,count,narrowWord]
  rw [fq,eq] at pu
  change PrivateCursor code a u (if (word32 fresh.length == Controller.word32 4096) then 0x2f23 else 0x2d02) at pu
  rw [eq32 (by omega) (by decide)] at pu
  have hu := ha.move pu (by rw [gu,gq,gg,gf,ge,gd,gc,gb]; rfl) (by rw [gu,gq,gg,gf,ge,gd,gc,gb]; rfl)
  by_cases full : fresh.length = 4096
  · rw [decide_eq_true full] at hu
    have bad : ¬ fresh.length < callCapacity := by change ¬ fresh.length < 4096; omega
    exact .inl ⟨by rw [remember,ite_eq_right (fun good => bad good.2.1)],
      certRejectBoth hu (by rw [gu,gq,gg,gf,ge,gd,gc,BitVec.xor_self]; rfl) (by rw [gu,gq,gg]; rfl)⟩
  rw [decide_eq_false full] at hu
  refine .inr ⟨u,hu,⟨pu.mem.symm ▸ cur,pu.mem.symm ▸ stride,by omega⟩,?_,?_,?_,?_,by rw [gu,gq,count]⟩
  · rw [gu,gq,gg,gf,ge,gd,gc,gb,w.regs]; exact h.start
  · rw [octet,gu,gq,gg,gf,ge,gd,gc,gb,w.regs]; exact h.byte
  · rw [gu,gq,gg,gf,ge,gd,gc,gb,w.regs]; exact h.len
  rw [gu,gq,gg,gf,ge,gd,gc,gb,w.regs]; exact h.batch

structure ProtectedSearch (s t : X86.State σ) (pc : Nat) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (call : Call) (todo : List Item)
    (fresh : List Bytes) (i : Nat) : Prop extends ProtectedGuarded .receive code s t pc where
  check : Checking s t.external state raw pair items acc call todo fresh
  slot9 : Cell s t.external 9 (word call.id.length)
  start : gpr t 13 = word (idStart acc)
  ptr : gpr t 14 = idSource acc
  byte : octet t 8 = BitVec.ofNat 8 call.id.length
  index : gpr t 3 = word i
  record : gpr t 12 = idPtr i + 1
  count : gpr t 1 = word fresh.length

theorem ProtectedSearch.same (h : ProtectedSearch s t pc state raw pair items acc call todo fresh i)
    (p : PrivateCursor code t u j) (g : gpr u = gpr t) :
    ProtectedSearch s u j state raw pair items acc call todo fresh i :=
  ⟨h.toProtectedGuarded.same p g,p.mem.symm ▸ h.check,p.mem.symm ▸ h.slot9,by rw [g,h.start],
    by rw [g,h.ptr],by rw [octet,g]; exact h.byte,by rw [g,h.index],by rw [g,h.record],
    by rw [g,h.count]⟩

theorem certBeginSearch [Separate σ] (h : ProtectedForSearch s t state raw pair items acc call todo fresh) :
    (fresh.length = 0 ∧ ∃ u, ProtectedIDAt s u 0x2d65 state raw pair items acc call todo fresh) ∨
    (0 < fresh.length ∧ ∃ u, ProtectedSearch s u 0x2d19 state raw pair items acc call todo fresh 0) := by
  have bound := h.check.room
  have limit := h.check.item.limit
  have room := h.check.item.idRoom
  obtain ⟨a,pa,ga⟩ := step2d02 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2d05 pa
  obtain ⟨c,pc,gc,fc⟩ := step2d08 pb
  obtain ⟨d,pd,gd⟩ := step2d0a pc
  have ptr : gpr d 14 = idSource acc := by
    rw [gd,gc,gb,ga,dword,h.start,narrowWord,widen32 (by omega)]
    change word (idStart acc) + gpr t 12 = _
    rw [h.batch,BitVec.add_comm]; rfl
  have cnt : dword b 1 = word32 fresh.length := by
    rw [dword,gb,ga]; change (gpr t 1).setWidth 32 = _; rw [h.count,narrowWord]
  rw [fc,cnt,show (0 : BitVec 32) = Controller.word32 0 from rfl,eq32 (by omega) (by decide)] at pd
  have hd := h.toProtectedGuarded.move pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have check : Checking s d.external state raw pair items acc call todo fresh := pd.mem.symm ▸ h.check
  by_cases empty : fresh.length = 0
  · rw [decide_eq_true empty] at hd
    obtain ⟨u,pu,gu⟩ := step2d63 (PrivateCursor.start hd.toSite)
    refine .inl ⟨empty,u,hd.move pu (by rw [gu]; rfl) (by rw [gu]; rfl),pu.mem.symm ▸ check,
      ?_,by rw [gu]; exact ptr,?_,?_,?_,?_⟩
    · rw [gu,gd,gc,gb,ga]; exact h.start
    · rw [octet,gu,gd,gc,gb,ga]; exact h.byte
    · rw [gu,gd,gc,gb,ga]; exact h.len
    · rw [gu,gd,gc,gb,ga]; exact h.batch
    rw [gu,empty,BitVec.xor_self]; rfl
  rw [decide_eq_false empty] at hd
  obtain ⟨e,we⟩ := step2d0c hd.toSite (by rw [addr9 hd.toWork]; exact slotWrite hd.toWork 9)
  rw [addr9 hd.toWork] at we
  obtain ⟨he,cell,de⟩ := certPutCell hd 9 we
  have len : gpr d 3 = word call.id.length := by rw [gd,gc,gb,ga]; exact h.len
  rw [len] at cell
  have sp := depth h.toWork
  have enough := sp
  unfold Space at enough
  have next : Checking s e.external state raw pair items acc call todo fresh :=
    ⟨check.toCurrent.scratch (de.widen (by unfold Scratch; intros; omega)) sp,
      check.stride.move de sp (by unfold Free; intros; omega),bound⟩
  obtain ⟨f,pf,gf⟩ := step2d10 (PrivateCursor.start he.toSite)
  obtain ⟨u,pu,gu⟩ := step2d17 pf
  refine .inr ⟨by omega,u,he.move pu (by rw [gu,gf]; rfl) (by rw [gu,gf]; rfl),
    pu.mem.symm ▸ next,pu.mem.symm ▸ cell,?_,?_,?_,?_,?_,?_⟩
  · rw [gu,gf,we.regs,gd,gc,gb,ga]; exact h.start
  · rw [gu,gf,we.regs]; exact ptr
  · rw [octet,gu,gf,we.regs,gd,gc,gb,ga]; exact h.byte
  · rw [gu,BitVec.xor_self]; rfl
  · rw [gu,gf]; rfl
  rw [gu,gf,we.regs,gd,gc,gb,ga]; exact h.count

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
