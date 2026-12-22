import Harness.Proofs.ProcessHighDeliverProtectedCall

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

structure ProtectedLoop (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc todo : List Item) (fresh : List Bytes) : Prop
    extends ProtectedGuarded .receive code s t 0x2c89 where
  fixed : Stable s t.external state raw pair items
  parts : items = acc ++ todo
  seen : Seen t.external fresh
  previous : PrefixAt t.external acc fresh.length
  count : Count s t.external (commands acc).length
  index : gpr t 6 = word acc.length
  pos : gpr t 13 = word (indexOf acc)
  batch : gpr t 12 = batchPtr
  base : gpr t 2 = 0x1004666b0
  size : gpr t 15 = word pair.1.length

theorem certInitLoop [Separate σ] (h : ProtectedBegin s t state raw pair items) :
    ∃ u, ProtectedLoop s u state raw pair items [] items state.seen := by
  have ge : 1 < pair.1.length := by rw [h.wire]; exact nontrivial h.valid
  have lt : pair.1.length ≤ 0x100000 := by rw [h.wire]; exact h.valid.2.2.2.2
  obtain ⟨a,wa⟩ := step2c5e h.toSite (by rw [addr8 h.toWork]; exact slotWrite h.toWork 8)
  rw [addr8 h.toWork] at wa
  obtain ⟨ha,size,da⟩ := certPutCell h.toProtectedGuarded 8 wa
  rw [h.size] at size
  obtain ⟨b,pb,gb,fb⟩ := step2c62 (PrivateCursor.start ha.toSite)
  obtain ⟨c,pc,gc⟩ := step2c65 pb
  have ne : (dword a 6 == 1) = false := by
    rw [dword,wa.regs,h.size,shrink32 (by omega),beq_eq_false_iff_ne]
    intro e
    have x := congrArg BitVec.toNat e
    rw [natWord32 (by omega)] at x
    change _ = 1 at x; omega
  rw [fb,ne] at pc
  have hc := ha.same pc (gc.trans gb)
  obtain ⟨d,wd⟩ := step2c6b hc.toSite (by rw [addr11 hc.toWork]; exact slotWrite hc.toWork 11)
  rw [addr11 hc.toWork] at wd
  obtain ⟨hd,len,dd⟩ := certPutCell hc 11 wd
  rw [gc,gb,wa.regs,h.len] at len
  obtain ⟨e,pe,ee⟩ := step2c6f (PrivateCursor.start hd.toSite)
  obtain ⟨f,pf,gf⟩ := step2c75 pe
  obtain ⟨g,pg,gg⟩ := step2c7c pf
  have hg := hd.move pg (by rw [gg,gf,ee]; rfl) (by rw [gg,gf,ee]; rfl)
  obtain ⟨q,wq⟩ := step2c7e hg.toSite (by
    rw [addrCount hg.toWork]; exact hg.saved.live.write (hg.slot (commandOK hg.toWork)))
  rw [addrCount hg.toWork] at wq
  obtain ⟨hq,dq,count⟩ := hg.localStore wq (commandOK hg.toWork)
  have sp := depth h.toWork
  have enough := sp
  unfold Space at enough
  have off := commandPos hg.toWork
  let changed := fun j => ((stackPtr s).toNat - 64 ≤ j ∧ j < (stackPtr s).toNat - 56) ∨
    ((stackPtr s).toNat - 88 ≤ j ∧ j < (stackPtr s).toNat - 80) ∨
    ((stackPtr s).toNat - 52 ≤ j ∧ j < (stackPtr s).toNat - 48)
  have delta : Delta t.external q.external changed := by
    refine (da.widen (by unfold changed; intros; omega)).trans ?_
    rw [← pc.mem]
    refine (dd.widen (by unfold changed; intros; omega)).trans ?_
    rw [← pg.mem]
    exact dq.widen (by unfold changed Span; intros; omega)
  have sz : Cell s q.external 8 (word pair.1.length) := by
    rw [← pc.mem] at size
    have tmp := size.move dd sp (by unfold Free; intros; omega)
    rw [← pg.mem] at tmp
    exact tmp.move dq sp (by unfold Free Span; intros; omega)
  rw [← pg.mem] at len
  have same := h.fields.move delta (by unfold Free changed; intros; omega)
  have loc : batchPtr.toNat = 0x1003666b0 := rfl
  have fixed : Stable s q.external state raw pair items :=
    ⟨same.proj,same.hist,
      h.data.transport (toDecoder delta (by unfold changed; intros; omega))
        (by unfold changed; intros; omega),
      delta.bytes h.bytes (by omega) (by unfold changed; intros; omega),sz,
      h.src.move delta sp (by unfold Free changed; intros; omega),
      len.move dq sp (by unfold Free Span; intros; omega),h.wire,h.valid⟩
  obtain ⟨u,pu,gu⟩ := step2c85 (PrivateCursor.start hq.toSite) (by rw [addr8 hq.toWork]; exact slotRead hq.toWork 8)
  have hu := hq.move pu (by rw [gu]; rfl) (by rw [gu]; rfl)
  refine ⟨u,hu,pu.mem.symm ▸ fixed,rfl,pu.mem.symm ▸ same.seen,fun _ bad => (Nat.not_lt_zero _ bad).elim,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [pu.mem]; exact count
  · rw [gu,wq.regs,gg,BitVec.xor_self]; rfl
  · rw [gu,wq.regs,gg,gf,ee]; rfl
  · rw [gu,wq.regs,gg,gf,ee,wd.regs,gc,gb,wa.regs]; exact h.batch
  · rw [gu,wq.regs,gg,gf]; rfl
  rw [gu,addr8 hq.toWork]; exact sz

structure ProtectedTagged (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (it : Item) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t (branch it) where
  cur : Current s t.external state raw pair items acc it todo fresh
  pos : gpr t 13 = word (indexOf acc)
  batch : gpr t 12 = batchPtr
  base : gpr t 2 = 0x1004666b0
  size : gpr t 15 = word pair.1.length
  stride : gpr t 1 = word (16*acc.length)
  next : gpr t 3 = word (indexOf acc + 1)

theorem certReadTag (h : ProtectedLoop s t state raw pair items acc (it::todo) fresh) :
    ∃ u, ProtectedGuarded .receive code s u 0x2c98 ∧ u.external = t.external ∧
      gpr u = setReg (setReg (gpr t) 1 (word (16*acc.length))) 0 (word (tag it)) := by
  have item : AtItem t.external pair items acc it todo :=
    ⟨h.parts,h.fixed.wire,h.fixed.valid,h.fixed.bytes⟩
  have size := item.limit
  have room := item.room
  unfold payloadPos lengthPos at room
  obtain ⟨a,pa,ga⟩ := step2c89 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2c8c pa
  obtain ⟨c,pc,gc⟩ := step2c90 pb
  have hc := h.toProtectedGuarded.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have val : gpr c 0 = word (indexOf acc) := by
    rw [gc,dword,gb,ga]; change ((gpr t 13).setWidth 32).setWidth 64 = _
    rw [h.pos,narrowWord,widen32 (by omega)]
  have loc : gpr c 0 + (gpr c 12 <<< (0 : Nat)) + 0 = bump batchPtr (indexOf acc) := by
    rw [val,show gpr c 12 = batchPtr by rw [gc,gb,ga]; exact h.batch,batchOffset]
  obtain ⟨u,pu,gu⟩ := step2c93 pc (by rw [loc]; exact batchRead hc.toWork (by omega))
  refine ⟨u,h.toProtectedGuarded.move pu (by rw [gu,gc,gb,ga]; rfl) (by rw [gu,gc,gb,ga]; rfl),pu.mem,?_⟩
  have stride : gpr a 1 = word acc.length := by rw [ga]; exact h.index
  rw [gu,loc,pc.mem,item.tagValue,gc,gb,stride,scale16,ga]
  funext i
  simp only [setReg]
  by_cases zero : i = 0 <;> by_cases one : i = 1 <;> simp only [zero,one,↓reduceIte] <;> rfl

theorem certTagged [Separate σ] (h : ProtectedLoop s t state raw pair items acc (it::todo) fresh) :
    ∃ u, ProtectedTagged s u state raw pair items acc it todo fresh := by
  have item : AtItem t.external pair items acc it todo :=
    ⟨h.parts,h.fixed.wire,h.fixed.valid,h.fixed.bytes⟩
  have size := item.limit
  have room := item.room
  unfold payloadPos lengthPos at room
  have idx := item.index
  have pos := actionAddr acc.length idx
  have tagHi := tagBound it
  obtain ⟨a,ha,ma,ga⟩ := certReadTag h
  have loc : gpr a 1 + (gpr a 2 <<< (0 : Nat)) + 0 = actionPtr acc.length := by
    rw [ga]; change word (16*acc.length) + (gpr t 2 <<< (0 : Nat)) + 0 = _
    rw [h.base,actionOffset]
  have ok : Writable (actionPtr acc.length) 4 := .inl (by omega)
  obtain ⟨b,wb⟩ := step2c98 ha.toSite (by rw [loc]; exact ha.saved.live.write ok)
  rw [loc] at wb
  obtain ⟨hb,db,vb⟩ := ha.store wb ok (by
    intro j f; right; unfold Span at f; change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by omega)
  have kind : dword a 0 = word32 (tag it) := by rw [dword,ga]; exact narrowWord _
  obtain ⟨c,pc,gc,fc⟩ := step2c9b (PrivateCursor.start hb.toSite)
  obtain ⟨d,pd,gd⟩ := step2c9e pc
  have eq : dword b 0 = word32 (tag it) := by rw [dword,wb.regs]; exact kind
  rw [fc,eq,natWord32 (by omega),decide_eq_true tagHi] at pd
  have hd := hb.same pd (gd.trans gc)
  obtain ⟨e,we⟩ := step2ca4 hd.toSite (by rw [addr13 hd.toWork]; exact slotWrite hd.toWork 13)
  rw [addr13 hd.toWork] at we
  obtain ⟨he,index,de⟩ := certPutCell hd 13 we
  have sp := depth h.toWork
  have suff := sp
  unfold Space at suff
  have delta : Delta t.external e.external (Iteration s acc.length fresh.length) := by
    rw [← ma]
    refine (db.widen (by unfold Span Iteration; intros; omega)).trans ?_
    rw [← pd.mem]
    exact de.widen (by unfold Iteration; intros; omega)
  have cur : Current s e.external state raw pair items acc it todo fresh := by
    refine ⟨h.fixed.move delta sp,h.parts,?_,h.previous.move delta sp (Nat.le_refl _) h.seen.small,
      ?_,?_,?_⟩
    · have old : Seen a.external fresh := ma.symm ▸ h.seen
      have tmp := old.move db (by unfold Free Span; intros; omega)
      rw [← pd.mem] at tmp
      exact tmp.move de (by unfold Free; intros; omega)
    · have old : Count s b.external (commands acc).length :=
        (ma.symm ▸ h.count : Count s a.external _).move db sp (by unfold Free Span; intros; omega)
      rw [← pd.mem] at old
      exact old.move de sp (by unfold Free; intros; omega)
    · rw [gd,gc,wb.regs,ga] at index; rw [← h.index]; exact index
    rw [de.load _ _ (by omega) (by intros; omega),pd.mem,vb (by decide) (by decide),kind]
  obtain ⟨f,pf,gf⟩ := step2ca8 (PrivateCursor.start he.toSite)
  obtain ⟨g,pg,gg,fg⟩ := step2cac pf
  obtain ⟨u,pu,gu⟩ := step2cae pg
  have v : octet f 0 = (word (tag it)).setWidth 8 := by
    rw [octet,gf,we.regs,gd,gc,wb.regs,ga]; rfl
  rw [fg,v,select] at pu
  refine ⟨u,he.move pu (by rw [gu,gg,gf]; rfl) (by rw [gu,gg,gf]; rfl),
    pu.mem.symm ▸ cur,?_,?_,?_,?_,?_,?_⟩
  · rw [gu,gg,gf,we.regs,gd,gc,wb.regs,ga]; exact h.pos
  · rw [gu,gg,gf,we.regs,gd,gc,wb.regs,ga]; exact h.batch
  · rw [gu,gg,gf,we.regs,gd,gc,wb.regs,ga]; exact h.base
  · rw [gu,gg,gf,we.regs,gd,gc,wb.regs,ga]; exact h.size
  · rw [gu,gg,gf,we.regs,gd,gc,wb.regs,ga]; rfl
  rw [gu,gg,gf,we.regs,gd,gc,wb.regs,ga]
  change ((gpr t 13 + 1).setWidth 32).setWidth 64 = _
  rw [h.pos,plusOne,narrowWord,widen32 (by omega)]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
