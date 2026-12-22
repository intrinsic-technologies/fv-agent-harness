import Harness.Proofs.ProcessHighDeliverProtectedLength
import Harness.Proofs.ProcessHighDeliverProtectedWriter
import Harness.Proofs.HighAdmitProtectedLeaves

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

section
variable [Separate σ]

theorem certScanPayload [StackModel σ] (text : ProtectedText) (h : ProtectedPayload s t 0x2e58 state raw pair items acc it todo fresh) :
    ∃ u, ProtectedPayload s u 0x2e6d state raw pair items acc it todo fresh := by
  have item := h.frame.item
  have lim := item.limit
  have room := item.room
  have pos := batchPos (i := payloadPos acc it) (by omega)
  obtain ⟨a,pa,ga⟩ := step2e58 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2e5a pa
  obtain ⟨c,pc,gc⟩ := step2e5d pb
  have hc := h.toProtectedGuarded.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have ptr : gpr c 7 = bump batchPtr (payloadPos acc it) := by
    rw [gc,gb,ga,dword,h.pos,narrowWord,widen32 (by omega)]
    change word (payloadPos acc it) + gpr t 12 = _
    rw [h.batch,BitVec.add_comm]; rfl
  have size : dword c 6 = word32 (payload it).length := by
    have len : dword b 13 = word32 (payload it).length := by
      rw [dword,gb,ga]; change (gpr t 13).setWidth 32 = _
      rw [h.len,narrowWord]
    rw [dword,gc,len]; exact low32 _
  have src : Static c.external (gpr c 7) (payload it) := by
    rw [pc.mem,ptr]
    exact ⟨⟨.inl (.inl (by omega)),item.payloadBytes⟩,by omega⟩
  obtain ⟨d,call,ok⟩ := hc.scan text (step2e60 hc.toSite) src size (by omega)
  have hd := hc.lib call (by decide)
  rw [(payValid item.ok).2.1] at ok
  obtain ⟨e,pe,ge,fe⟩ := step2e65 (PrivateCursor.start hd.toSite)
  obtain ⟨u,pu,gu⟩ := step2e67 pe
  rw [fe,dword,ok] at pu
  have sp := below hc.toWork
  have delta : Delta t.external u.external (Finishing s acc.length) := by
    rw [pu.mem,← pc.mem]
    exact call.delta.widen (by unfold Below Finishing; intros; omega)
  refine ⟨u,hd.same pu (gu.trans ge),h.frame.move delta (depth h.toWork),?_,?_,?_,?_,?_⟩
  · rw [gu,ge,call.saved 3 (by decide),gc,gb,ga]; exact h.pos
  · rw [gu,ge,call.saved 12 (by decide),gc,gb,ga]; exact h.batch
  · rw [gu,ge,call.saved 13 (by decide),gc,gb,ga]; exact h.len
  · rw [gu,ge,call.saved 15 (by decide),gc,gb,ga]; exact h.size
  rw [gu,ge,call.saved 14 (by decide),gc,gb,ga]; exact h.stride

end

structure ProtectedStored (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc todo : List Item) (fresh : List Bytes) : Prop
    extends ProtectedGuarded .receive code s t 0x2e8f where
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
  total : gpr t 1 = word items.length

theorem certRecord [Separate σ] (h : ProtectedPayload s t 0x2e6d state raw pair items acc it todo fresh) :
    ∃ u, ProtectedStored s u state raw pair items (acc ++ [it]) todo fresh := by
  have idx := h.frame.item.index
  have pos := actionAddr acc.length idx
  have p8 : (actionPtr acc.length + 8).toNat = (actionPtr acc.length).toNat + 8 := addr _ 8 (by omega)
  have p12 : (actionPtr acc.length + 12).toNat = (actionPtr acc.length).toNat + 12 := addr _ 12 (by omega)
  obtain ⟨a,pa,ga⟩ := step2e6d (PrivateCursor.start h.toSite)
  have ha := h.toProtectedGuarded.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have ptr : gpr a 14 + (gpr a 2 <<< (0 : Nat)) = actionPtr acc.length := by
    rw [ga,BitVec.shiftLeft_zero]
    change gpr t 14 + 0x1004666b0 = _
    rw [h.stride,BitVec.add_comm]; rfl
  have ok : Writable (actionPtr acc.length + 8) 4 := .inl (by omega)
  obtain ⟨b,wb⟩ := step2e74 ha.toSite (by rw [ptr]; exact ha.saved.live.write ok)
  rw [ptr] at wb
  obtain ⟨hb,db,vb⟩ := ha.store wb ok (by
    intro j f; right; unfold Span at f; change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by omega)
  have wr : Writable (actionPtr acc.length + 12) 4 := .inl (by omega)
  have ptr' : gpr b 14 + (gpr b 2 <<< (0 : Nat)) = actionPtr acc.length := by rw [wb.regs,ptr]
  obtain ⟨c,wc⟩ := step2e79 hb.toSite (by rw [ptr']; exact hb.saved.live.write wr)
  rw [ptr'] at wc
  obtain ⟨hc,dc,vc⟩ := hb.store wc wr (by
    intro j f; right; unfold Span at f; change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by omega)
  have delta : Delta t.external c.external (Finishing s acc.length) := by
    rw [← pa.mem]
    exact (db.widen (by unfold Span Finishing; intros; omega)).trans
      (dc.widen (by unfold Span Finishing; intros; omega))
  have fr := h.frame.move delta (depth h.toWork)
  have item := fr.item
  have lim := item.limit
  have room := item.room
  have loc : dword a 3 = word32 (payloadPos acc it) := by
    rw [dword,ga]; change (gpr t 3).setWidth 32 = _; rw [h.pos,narrowWord]
  have len : dword b 13 = word32 (payload it).length := by
    rw [dword,wb.regs,ga]; change (gpr t 13).setWidth 32 = _; rw [h.len,narrowWord]
  have ready : RecordAt c.external acc.length fresh.length it := by
    refine ⟨fr.link,(vc (by decide) (by decide)).trans len,
      payloadPos acc it,?_,by omega,item.payloadBytes⟩
    rw [dc.load _ _ (by omega) (by unfold Span; intros; omega),vb (by decide) (by decide),loc]
  obtain ⟨d,pd,gd⟩ := step2e7e (PrivateCursor.start hc.toSite)
  have hd := hc.move pd (by rw [gd]; rfl) (by rw [gd]; rfl)
  obtain ⟨e,pe,ge⟩ := step2e81 pd (by rw [addr13 hd.toWork]; exact slotRead hd.toWork 13)
  obtain ⟨f,pf,gf⟩ := step2e85 pe
  have hf := hc.move pf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  obtain ⟨u,pu,gu⟩ := step2e88 pf (hf.saved.live.read (.inl (.inl (by decide))))
  have hu := hc.move pu (by rw [gu,gf,ge,gd]; rfl) (by rw [gu,gf,ge,gd]; rfl)
  refine ⟨u,hu,pu.mem.symm ▸ fr.fixed,by rw [fr.parts,List.append_assoc]; rfl,
    pu.mem.symm ▸ fr.seen,pu.mem.symm ▸ fr.previous.extend ready,pu.mem.symm ▸ fr.count,
    ?_,?_,?_,?_,?_,?_⟩
  · have offset := fr.index
    unfold Cell at offset
    rw [gu,gf,ge,addr13 hd.toWork,pd.mem,offset,List.length_append,List.length_singleton]
    exact plusOne _
  · have p : dword c 3 = word32 (payloadPos acc it) := by rw [dword,wc.regs,wb.regs]; exact loc
    have n : dword c 13 = word32 (payload it).length := by rw [dword,wc.regs]; exact len
    rw [gu,gf,ge,gd,p,n,plus32,widen32 (by omega),indexNext,Nat.add_comm]
    rfl
  · rw [gu,gf,ge,gd,wc.regs,wb.regs,ga]; exact h.batch
  · rw [gu,gf,ge,gd,wc.regs,wb.regs,ga]; rfl
  · rw [gu,gf,ge,gd,wc.regs,wb.regs,ga]; exact h.size
  rw [gu,pf.mem]
  change (memLoad c.external batchPtr 8).setWidth 64 = _
  rw [fr.fixed.count]
  have small : items.length ≤ 8 := fr.fixed.valid.1.2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Controller.natWord (by omega)]

def ProtectedProgress (s : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items acc todo : List Item) (fresh : List Bytes) : Prop :=
  match todo with
  | [] => ProtectedReturns .receive s (outcome state pair items fresh)
  | _ :: _ => ∃ u, ProtectedLoop s u state raw pair items acc todo fresh

variable [Separate σ] [StackModel σ]

theorem certAdvance (hh : HistoryRun σ) (h : ProtectedStored s t state raw pair items acc todo fresh)
    (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000) (l : Decode.Loaded s.external) :
    ProtectedProgress s state raw pair items acc todo fresh := by
  obtain ⟨a,pa,ga,fa⟩ := step2e8f (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2e92 pa
  have small : items.length ≤ 8 := h.fixed.valid.1.2
  have parts := h.parts
  have limit := h.fixed.limit
  have size := totals parts h.fixed.wire
  have sub : acc.length ≤ items.length := by rw [parts,List.length_append]; omega
  rw [fa,h.total,h.index,Controller.natWord (by omega),Controller.natWord (by omega)] at pb
  have hb := h.toProtectedGuarded.same pb (gb.trans ga)
  cases todo with
  | nil =>
    rw [List.append_nil] at parts
    subst items
    rw [decide_eq_false (Nat.lt_irrefl _)] at hb
    have eq : pair.1.length = indexOf acc := by simpa using size
    exact certConclude hh args fit l hb (pb.mem.symm ▸ h.fixed.complete h.seen h.previous)
      (by rw [gb,ga,h.batch]) (pb.mem.symm ▸ h.fixed.len) (pb.mem.symm ▸ h.count)
      (by rw [gb,ga,h.index,h.total]) (by rw [gb,ga,h.pos,h.size,eq])
  | cons it rest =>
    have lt : acc.length < items.length := by rw [parts,List.length_append,List.length_cons]; omega
    have ne : indexOf acc < pair.1.length := by
      rw [size,List.flatMap_cons,List.length_append]; have := encodedLarge it; omega
    rw [decide_eq_true lt] at hb
    obtain ⟨c,pc,gc,fc⟩ := step2e94 (PrivateCursor.start hb.toSite)
    obtain ⟨u,pu,gu⟩ := step2e97 pc
    rw [fc,dword,dword,gb,ga,h.pos,h.size,narrowWord,narrowWord,eq32 (by omega) (by omega),
      decide_eq_false (Nat.ne_of_lt ne)] at pu
    have hu := hb.same pu (gu.trans gc)
    have eq := pu.mem.trans pb.mem
    refine ⟨u,hu,eq.symm ▸ h.fixed,parts,eq.symm ▸ h.seen,eq.symm ▸ h.previous,
      eq.symm ▸ h.count,?_,?_,?_,?_,?_⟩
    · rw [gu,gc,gb,ga,h.index]
    · rw [gu,gc,gb,ga,h.pos]
    · rw [gu,gc,gb,ga,h.batch]
    · rw [gu,gc,gb,ga,h.base]
    rw [gu,gc,gb,ga,h.size]

theorem certPayloadStep (text : ProtectedText) (hh : HistoryRun σ) (h : ProtectedMarked s t state raw pair items acc it todo fresh)
    (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000) (l : Decode.Loaded s.external) :
    ProtectedProgress s state raw pair items (acc ++ [it]) todo fresh := by
  obtain ⟨a,ha,ptr⟩ := certBounds h
  obtain ⟨b,hb⟩ := certArgLimit ha ptr
  obtain ⟨c,hc⟩ := certScanPayload text hb
  obtain ⟨d,hd⟩ := certRecord hc
  exact certAdvance hh hd args fit l

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
