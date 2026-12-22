import Harness.Proofs.ProcessHighDeliverProtectedSearch
import Harness.Proofs.ProcessHighDeliverProtectedIdText
import Harness.Proofs.ProcessHighDeliverProtectedLength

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

structure ProtectedInserted (s t : X86.State σ) (m : σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (call : Call) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t 0x2dd3 where
  check : Checking s m state raw pair items acc call todo fresh
  deltaID : Delta m t.external (Inserting s fresh.length)
  id : Identity t.external fresh.length call.id
  start : gpr t 13 = word (idStart acc)
  len : gpr t 3 = word call.id.length
  batch : gpr t 12 = batchPtr

theorem certInsert [Separate σ] [StackModel σ]
    (h : ProtectedIDAt s t 0x2daf state raw pair items acc call todo fresh)
    (count : gpr t 2 = word call.id.length) :
    ∃ u, ProtectedInserted s u t.external state raw pair items acc call todo fresh := by
  obtain ⟨a,pa,ga⟩ := step2daf (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2db2 pa
  obtain ⟨c,pc,gc⟩ := step2db6 pb
  obtain ⟨d,pd,gd⟩ := step2db9 pc
  obtain ⟨e,pe,ge⟩ := step2dc0 pd
  obtain ⟨f,pf,gf⟩ := step2dc4 pe
  have hf := h.toProtectedGuarded.move pf (by rw [gf,ge,gd,gc,gb,ga]; rfl) (by rw [gf,ge,gd,gc,gb,ga]; rfl)
  have off : gpr c 1 = word (65*fresh.length) := by
    rw [gc,gb,ga]; change (gpr t 0 <<< (6 : Nat)) + gpr t 0 = _
    rw [h.index,scale65]
  have p : gpr f 7 = idPtr fresh.length + 1 := by
    rw [gf,ge,noOffset,BitVec.shiftLeft_zero,gd]
    change (0x100866740 : Word) + gpr c 1 + 1 = _
    rw [off]; rfl
  have first : gpr f 7 + 0xffffffffffffffff = idPtr fresh.length := by rw [p,subOne]
  have pos := idAddr fresh.length h.check.room
  have bound := h.check.room
  have size : call.id.length ≤ 64 := h.check.item.idOk.1.2
  have dest : (idPtr fresh.length + 1).toNat = (idPtr fresh.length).toNat + 1 := addr _ 1 (by omega)
  have ok : Writable (idPtr fresh.length) 1 := .inl (by omega)
  obtain ⟨g,wg⟩ := step2dc7 hf.toSite (by rw [first]; exact hf.saved.live.write ok)
  rw [first] at wg
  obtain ⟨hg,dg,vg⟩ := hf.store wg ok (by
    intro j v; right; unfold Span at v; change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by omega)
  obtain ⟨q,pq,gq⟩ := step2dcb (PrivateCursor.start hg.toSite)
  have hq := hg.move pq (by rw [gq]; rfl) (by rw [gq]; rfl)
  have ptr : gpr q 7 = idPtr fresh.length + 1 := by rw [gq,wg.regs]; exact p
  have src : gpr q 6 = idSource acc := by rw [gq,wg.regs,gf,ge,gd,gc,gb,ga]; exact h.ptr
  have num : gpr q 2 = word call.id.length := by rw [gq,wg.regs,gf,ge,gd,gc,gb,ga]; exact count
  have room := h.check.item.idRoom
  have small := h.check.item.limit
  have fromAddr : (idSource acc).toNat = 0x1003666b0 + idStart acc := batchPos (by omega)
  have input : Static q.external (gpr q 6) call.id := by
    rw [src,pq.mem]
    have old : Static f.external (idSource acc) call.id := pf.mem.symm ▸ h.check.item.idBytes
    exact old.move dg (by unfold Free Span; intros; omega)
  obtain ⟨u,hu,ret,bytes⟩ := hq.copy (step2dce hq.toSite) input (by rw [ptr]; unfold Dest; omega)
    (by rw [ptr,src]; left; omega) num
  have sp := depth h.toWork
  have low := below hq.toWork
  unfold Space at sp
  have delta := ret.delta
  rw [ptr] at delta bytes
  have change : Delta t.external u.external (Inserting s fresh.length) := by
    rw [← pf.mem]
    refine (dg.widen (by unfold Inserting Span; intros; omega)).trans ?_
    rw [← pq.mem]
    exact delta.widen (by unfold CopyWrites Inserting Below Span; intros; omega)
  have len : memLoad u.external (idPtr fresh.length) 8 = BitVec.ofNat 8 call.id.length := by
    rw [delta.load _ _ (by omega) (by unfold CopyWrites Below Span; intros; omega),
      pq.mem,vg (by decide) (by decide),octet,gf,ge,gd,gc,gb,ga]
    exact h.byte
  refine ⟨u,hu,h.check,change,⟨bound,size,len,bytes⟩,?_,?_,?_⟩
  · rw [ret.saved 13 (by decide),gq,wg.regs,gf,ge,gd,gc,gb,ga]; exact h.start
  · rw [ret.saved 3 (by decide),gq,wg.regs,gf,ge,gd,gc,gb,ga]; exact h.len
  rw [ret.saved 12 (by decide),gq,wg.regs,gf,ge,gd,gc,gb,ga]; exact h.batch

structure ProtectedAdded (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc : List Item) (call : Call) (todo : List Item)
    (fresh : List Bytes) : Prop extends ProtectedGuarded .receive code s t 0x2de2 where
  cur : Current s t.external state raw pair items acc (.call call) todo (fresh ++ [call.id])
  stride : Cell s t.external 12 (word (16*acc.length))
  index : gpr t 0 = word fresh.length
  start : gpr t 13 = word (idStart acc)
  len : gpr t 3 = word call.id.length
  batch : gpr t 12 = batchPtr

theorem certBumpSeen [Separate σ] (h : ProtectedInserted s t m state raw pair items acc call todo fresh) :
    ∃ u, ProtectedAdded s u state raw pair items acc call todo fresh := by
  have sp := depth h.toWork
  have enough := sp
  unfold Space at enough
  have bound := h.check.room
  have pos := idAddr fresh.length bound
  have num : memLoad t.external 0x1008a7740 32 = word32 fresh.length := by
    rw [h.deltaID.load _ _ (by decide) (by
      intro j lo hi; change 0x1008a7740 ≤ j at lo; change j < 0x1008a7744 at hi
      unfold Inserting; omega),h.check.seen.count]
  obtain ⟨a,pa,ga⟩ := step2dd3 (PrivateCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb⟩ := step2dd9 pa
  have hb := h.toProtectedGuarded.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have ok : Writable 0x1008a7740 4 := .inl (by decide)
  obtain ⟨u,w⟩ := step2ddc hb.toSite (hb.saved.live.write ok)
  obtain ⟨hu,du,vu⟩ := hb.store w ok
    (by intro j v; right; change 0x1008a7740 ≤ j ∧ j < 0x1008a7744 at v
        change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by decide)
  have db : Delta t.external u.external (fun j => 0x1008a7740 ≤ j ∧ j < 0x1008a7744) :=
    pb.mem ▸ du
  have delta : Delta m u.external (NewID s fresh.length) :=
    (h.deltaID.widen (fun _ f => Or.inl f)).trans (db.widen (fun _ f => Or.inr f))
  have idx : gpr a 0 = word fresh.length := by rw [ga,num]; exact widen32 (by omega)
  have count : memLoad u.external 0x1008a7740 32 = word32 (fresh.length+1) := by
    rw [vu (by decide) (by decide),dword,gb,idx,plusOne,narrowWord]; exact low32 _
  have id := h.id.move db (by unfold Free; intros; omega)
  have seen := extendedSeen h.check.seen bound delta sp count id
  have ch : Delta m u.external (Iteration s acc.length fresh.length) :=
    delta.widen (by unfold Iteration NewID Inserting; intros; omega)
  have i := h.check.item.index
  have p := actionAddr acc.length i
  have cur : Current s u.external state raw pair items acc (.call call) todo (fresh ++ [call.id]) :=
    ⟨h.check.fixed.move ch sp,h.check.parts,seen,h.check.previous.move ch sp
      (by rw [List.length_append]; omega) h.check.seen.small,
      h.check.count.move delta sp (by unfold Free NewID Inserting; intros; omega),
      h.check.index.move delta sp (by unfold Free NewID Inserting; intros; omega),
      (delta.load _ _ (by omega) (by unfold NewID Inserting; intros; omega)).trans h.check.kind⟩
  refine ⟨u,hu,cur,h.check.stride.move delta sp (by unfold Free NewID Inserting; intros; omega),
    by rw [w.regs,gb]; exact idx,?_,?_,?_⟩
  · rw [w.regs,gb,ga]; exact h.start
  · rw [w.regs,gb,ga]; exact h.len
  rw [w.regs,gb,ga]; exact h.batch

theorem certLink [Separate σ] (h : ProtectedAdded s t state raw pair items acc call todo fresh) :
    ∃ u, ProtectedMarked s u state raw pair items acc (.call call) todo (fresh ++ [call.id]) := by
  have idx := h.cur.item.index
  have pos := actionAddr acc.length idx
  have p4 : (actionPtr acc.length + 4).toNat = (actionPtr acc.length).toNat + 4 := addr _ 4 (by omega)
  have sp := depth h.toWork
  have enough := sp
  unfold Space at enough
  obtain ⟨a,pa,ga⟩ := step2de2 (PrivateCursor.start h.toSite)
  have ha := h.toProtectedGuarded.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨b,pb,gb⟩ := step2de9 pa (by rw [addr12 ha.toWork]; exact slotRead ha.toWork 12)
  have hb := h.toProtectedGuarded.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have off : gpr b 1 = word (16*acc.length) := by rw [gb,addr12 ha.toWork,pa.mem]; exact h.stride
  have base : gpr b 2 = 0x1004666b0 := by rw [gb,ga]; rfl
  have ptr : gpr b 1 + (gpr b 2 <<< (0 : Nat)) + 4 = actionPtr acc.length + 4 := by
    rw [off,base,BitVec.shiftLeft_zero,BitVec.add_comm (word _)]; rfl
  have ok : Writable (actionPtr acc.length + 4) 4 := .inl (by omega)
  obtain ⟨c,wc⟩ := step2ded hb.toSite (by rw [ptr]; exact hb.saved.live.write ok)
  rw [ptr] at wc
  obtain ⟨hc,dc,vc⟩ := hb.store wc ok (by
    intro j v; right; unfold Span at v; change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by omega)
  have val : memLoad c.external (actionPtr acc.length + 4) 32 = word32 fresh.length := by
    rw [vc (by decide) (by decide),dword,gb,ga]
    change (gpr t 0).setWidth 32 = _
    rw [h.index,narrowWord]
  obtain ⟨d,pd,gd⟩ := step2df1 (PrivateCursor.start hc.toSite)
  have hd := hc.move pd (by rw [gd]; rfl) (by rw [gd]; rfl)
  have wr : Writable (gpr d 5 + 0xffffffffffffffd4) 4 := by
    rw [addrCount hd.toWork]; exact hd.slot (commandOK hd.toWork)
  obtain ⟨e,we⟩ := step2df4 hd.toSite hd.saved.live wr
  rw [addrCount hd.toWork] at we
  obtain ⟨he,de,ve⟩ := hd.localStore we (commandOK hd.toWork)
  have cp := commandPos hd.toWork
  have old : Count s c.external (commands acc).length :=
    (pb.mem.symm ▸ h.cur.count : Count s b.external _).move dc sp (by unfold Free Span; intros; omega)
  have count : Count s e.external (commands (acc ++ [.call call])).length := by
    unfold Count at old ⊢
    rw [ve,pd.mem,old,addedCount,inc32]
  let changed := fun j => Span (actionPtr acc.length + 4) 4 j ∨ Span (commandPtr s) 4 j
  have delta : Delta t.external e.external changed := by
    rw [← pb.mem]
    refine (dc.widen (fun _ f => Or.inl f)).trans ?_
    rw [← pd.mem]; exact de.widen (fun _ f => Or.inr f)
  have step : Delta t.external e.external (Iteration s acc.length (fresh ++ [call.id]).length) :=
    delta.widen (by unfold changed Span Iteration; intros; omega)
  have seen := h.cur.seen.move delta (by unfold Free changed Span; intros; omega)
  have saved : Link e.external acc.length (fresh ++ [call.id]).length (.call call) := by
    refine ⟨idx,(delta.load _ _ (by omega) (by unfold changed Span; intros; omega)).trans h.cur.kind,?_⟩
    intro a eq
    cases eq
    have lt : fresh.length < (fresh ++ [call.id]).length := by simp
    refine ⟨fresh.length,lt,?_,by simpa using seen.records fresh.length lt⟩
    rw [de.load _ _ (by omega) (by unfold Span; intros; omega),pd.mem,val]
  have fr : PayloadFrame s e.external state raw pair items acc (.call call) todo (fresh ++ [call.id]) :=
    ⟨h.cur.fixed.move step sp,h.cur.parts,seen,h.cur.previous.move step sp (Nat.le_refl _)
      h.cur.seen.small,count,h.cur.index.move delta sp (by unfold Free changed Span; intros; omega),saved⟩
  have room := fr.item.idRoom
  have small := fr.item.limit
  have start : dword c 13 = word32 (idStart acc) := by
    rw [dword,wc.regs,gb,ga]; change (gpr t 13).setWidth 32 = _; rw [h.start,narrowWord]
  have len : dword c 3 = word32 call.id.length := by
    rw [dword,wc.regs,gb,ga]; change (gpr t 3).setWidth 32 = _; rw [h.len,narrowWord]
  have cur : dword e 13 = word32 (idStart acc + call.id.length) := by
    rw [dword,we.regs,gd,start,len,plus32]; exact low32 _
  obtain ⟨f,pf,gf⟩ := step2df7 (PrivateCursor.start he.toSite)
  have hf := he.move pf (by rw [gf]; rfl) (by rw [gf]; rfl)
  obtain ⟨u,pu,gu⟩ := step2dfa pf (by rw [addr8 hf.toWork]; exact slotRead hf.toWork 8)
  have hu := he.move pu (by rw [gu,gf]; rfl) (by rw [gu,gf]; rfl)
  refine ⟨u,hu,pu.mem.symm ▸ fr,?_,?_,?_,?_,?_⟩
  · rw [gu,gf,cur,idEnd,widen32 (by omega)]; rfl
  · rw [gu,gf,we.regs,gd,wc.regs,gb,ga]; exact h.batch
  · rw [gu,gf,we.regs,gd,wc.regs]; exact base
  · rw [gu,addr8 hf.toWork,pf.mem]; exact fr.fixed.size
  rw [gu,gf,we.regs,gd,wc.regs]; exact off

theorem certCommand [StackModel σ] [Separate σ]
    (h : ProtectedTagged s t state raw pair items acc (.call call) todo fresh) :
    (remember fresh call.id = none ∧ ProtectedReturns .receive s (close state)) ∨
    (remember fresh call.id = some (fresh ++ [call.id]) ∧
      ∃ u, ProtectedMarked s u state raw pair items acc (.call call) todo (fresh ++ [call.id])) := by
  rcases certUnique h with bad | ⟨yes,a,ha⟩
  · exact .inl bad
  obtain ⟨b,hb,n⟩ := certCheckID ha
  obtain ⟨c,hc⟩ := certInsert hb n
  obtain ⟨d,hd⟩ := certBumpSeen hc
  exact .inr ⟨yes,certLink hd⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
