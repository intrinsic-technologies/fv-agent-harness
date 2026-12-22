import Harness.Proofs.HighResponseCopy
import Harness.Proofs.HighEmitOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t : X86.State σ} {a stop : Nat} {raw bs : Bytes} {chunks : List Bytes}

variable [Separate σ] {n : Nat}

theorem bindRaw [StackModel σ] (p : InReply s t 0x3f70 bs.length)
    (h : Selected s t.external raw a stop chunks bs.length) (out : Resident t.external batchBase bs) :
    ∃ u, InReply s u 0x3f84 bs.length ∧ Selected s u.external raw a stop chunks bs.length ∧
      Resident u.external batchBase bs ∧ Resident u.external decoded raw := by
  obtain ⟨b,hb,gb⟩ := x3f70 (CertCursor.start (p.site bindingFound))
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,hc,gc⟩ := x3f77 (CertCursor.start (pb.site bindingFound)) (pb.read 112 8 (by decide) (by decide))
  have source : memLoad b.external (gpr b 5 + (-112#64)) 64 = rawBase := by
    rw [hb.mem,pb.bp]; exact h.source
  rw [source] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl) (by rw [gc]; rfl)
  obtain ⟨d,hd,gd⟩ := x3f7b (CertCursor.start (pc.site bindingFound)) (pc.read 104 8 (by decide) (by decide))
  have count : memLoad c.external (gpr c 5 + (-104#64)) 64 = BitVec.ofNat 64 raw.length := by
    rw [hc.mem,hb.mem,pc.bp]; exact h.count
  rw [count] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl)
  obtain ⟨e,w,call⟩ := x3f7f (pd.site bindingFound) pd.pushRoom
  have := p.args.depth
  have := p.size
  have := h.bound
  have rr : rawBase.toNat = 0x100fe7db0 := rfl
  have dd : decoded.toNat = 0x1009e7770 := rfl
  have bb : batchBase.toNat = 0x1003666b0 := rfl
  have input : Resident d.external rawBase raw := pd.total.bytes h.input (by omega)
    (by unfold ReplyWrites Spills; intros; omega)
  obtain ⟨u,q,ch,copy,_⟩ := pd.memcpy w (Nat.lt_of_lt_of_le (by decide) p.wide)
    (x := decoded) (by rw [gd,gc,gb]; rfl) (by rw [gd,gc]; rfl) (by rw [gd]; rfl)
    (.inr (by omega)) input (.inl (by omega)) (by omega) call
  rw [hd.mem,hc.mem,hb.mem] at ch
  exact ⟨u,q,h.transport p.args ch (by unfold CopyChanges SpanAt; intros; omega)
      (by unfold CopyChanges SpanAt; intros; omega),
    ch.bytes out (by omega) (by unfold CopyChanges SpanAt; intros; omega),copy⟩

theorem bindFields (p : InReply s t 0x3f84 n)
    (h : Selected s t.external raw a stop chunks n) (copy : Resident t.external decoded raw) :
    ∃ u, InReply s u 0x3f9d n ∧ Changed t.external u.external BindFields ∧
      Retained u.external raw a stop chunks := by
  have aa : (0x100de7770 : Word).toNat = 0x100de7770 := rfl
  have sz : (0x100de7774 : Word).toNat = 0x100de7774 := rfl
  have count : (0x1008a7748 : Word).toNat = 0x1008a7748 := rfl
  have dd : decoded.toNat = 0x1009e7770 := rfl
  have := p.args.depth
  have := h.bound
  have := h.upper
  have := h.lower
  obtain ⟨b,hb,gb⟩ := x3f84 (CertCursor.start (p.site bindingFound)) (p.read 64 8 (by decide) (by decide))
  have root : memLoad t.external (gpr t 5 + (-64#64)) 64 = BitVec.ofNat 64 a := by
    rw [p.bp]; exact h.root
  rw [root] at gb
  have pb := p.later hb (by rw [gb]; rfl) (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,wc⟩ := x3f88 (pb.site bindingFound) (pb.loaded.write stored_area.2.1)
  obtain ⟨pc,dc,root32⟩ := pb.fieldStore wc (by decide)
  have val : dword b 0 = BitVec.ofNat 32 a := by rw [dword,gb]; exact u32_narrow
  rw [val] at root32
  rw [hb.mem] at dc
  obtain ⟨d,hd,gd⟩ := x3f8e (CertCursor.start (pc.site bindingFound)) (pc.read 56 4 (by decide) (by decide))
  have f := p.args.localNat 56 (by decide)
  have := p.args.room.2
  have size : memLoad c.external (gpr c 5 + (-56#64)) 32 =
      BitVec.ofNat 32 (fragment true chunks).length := by
    rw [pc.bp]
    exact (dc.load (frameAt s 56) _ (by omega) (by unfold SpanAt; intros; omega)).trans h.size
  rw [size] at gd
  have pd := pc.later hd (by rw [gd]; rfl) (by rw [gd]; rfl) (by rw [gd]; rfl)
  obtain ⟨e,we⟩ := x3f91 (pd.site bindingFound) (pd.loaded.write stored_area.2.2)
  obtain ⟨pe,de,size32⟩ := pd.fieldStore we (by decide)
  have val2 : dword d 0 = BitVec.ofNat 32 (fragment true chunks).length := by
    rw [dword,gd]
    change ((BitVec.ofNat 32 _).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  rw [val2] at size32
  rw [hd.mem] at de
  obtain ⟨u,wu⟩ := x3f97 (pe.site bindingFound) (pe.loaded.write stored_area.1)
  obtain ⟨pu,du,count32⟩ := pe.fieldStore wu (by decide)
  rw [pe.len,h.len] at count32
  have delta : Changed t.external u.external BindFields :=
    ((dc.widen (by unfold BindFields SpanAt; intros; omega)).trans
      (de.widen (by unfold BindFields SpanAt; intros; omega))).trans
        (du.widen (by unfold BindFields SpanAt; intros; omega))
  have table : ∀ i, 0x1008a7750 ≤ i → i < 0x1009e7770 → ¬ BindFields i :=
    by unfold BindFields; intros; omega
  refine ⟨u,pu,delta,h.nonempty,h.bound,delta.bytes copy (by omega)
    (by unfold BindFields; intros; omega),count32,?_,?_,delta.table table (by omega) (by decide) h.table,
      h.lower,h.upper,h.entries.transport h.upper delta table⟩
  · unfold field32
    change memLoad u.external 0x100de7770 32 = _
    rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),
        de.load _ _ (by omega) (by unfold SpanAt; intros; omega),root32]
  · unfold field32
    change memLoad u.external 0x100de7774 32 = _
    rw [du.load _ _ (by omega) (by unfold SpanAt; intros; omega),size32]

theorem bindSuccess [StackModel σ] (exit : HighEpilogue) (p : InReply s t 0x3f70 bs.length)
    (h : Selected s t.external raw a stop chunks bs.length) (out : Resident t.external batchBase bs) :
    ∃ u, ReplyDone s u bs ∧ Retained u.external raw a stop chunks ∧ CertWalk s u := by
  obtain ⟨v,q,hv,batch,copy⟩ := bindRaw p h out
  obtain ⟨b,pb,d,r⟩ := bindFields q hv copy
  have := p.args.depth
  have := p.args.room.2
  have := p.size
  have bb : batchBase.toNat = 0x1003666b0 := rfl
  have written := d.bytes batch (by omega) (by unfold BindFields; intros; omega)
  have := p.args.localNat 476 (by decide)
  have size : memLoad b.external (gpr b 5 + (-476#64)) 32 = BitVec.ofNat 32 bs.length := by
    rw [pb.bp]
    exact (d.load (frameAt s 476) _ (by omega) (by unfold BindFields; intros; omega)).trans hv.batch
  obtain ⟨c,hc,gc⟩ := x3f9d (CertCursor.start (pb.site bindingFound)) (pb.read 476 4 (by decide) (by decide))
  obtain ⟨e,he,ge⟩ := x3fa4 hc
  rw [size] at gc
  have pe := pb.later he (by rw [ge,gc]; rfl) (by rw [ge,gc]; rfl) (by rw [ge,gc]; rfl)
  have val : dword e 15 = BitVec.ofNat 32 bs.length := by
    rw [dword,ge,gc]
    change ((BitVec.ofNat 32 bs.length).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  obtain ⟨u,ret,endMem,walk⟩ := pe.done val (he.mem.symm ▸ written) exit
  exact ⟨u,ret,(endMem.trans he.mem).symm ▸ r,walk⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
