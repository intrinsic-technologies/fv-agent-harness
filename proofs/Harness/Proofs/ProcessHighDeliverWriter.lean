import Harness.Proofs.ProcessHighDeliverMeasure
import Harness.Proofs.ServiceHistoryDeliveryOutcome

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Replay
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (CertStep CertWalk CertCursor SafeReturn)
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

def HistoryRun (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] : Prop :=
  ∀ {s : X86.State σ} {raw : Bytes} {pair : Bytes × Bytes},
    Decode.FunctionData s.external raw pair → pair.1 ≠ [] →
    Binary.Site Decode.historyCode s 0x3fbe → Decode.HistoryArgs s →
    Resident s.external (gpr s 7) raw → raw.length = (dword s 6).toNat →
    stackTop s = pcAt 0x2f06 →
    ∃ t, Decode.HistoryDone s t (if pair.2.length ≤ (dword s 1).toNat then pair.2 else []) ∧
      CertWalk s t

structure CertWriter (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items : List Item) (fresh : List Bytes) : Prop
    extends CertGuarded .receive code s t 0x2f01 where
  ledger : Ledger t.external state pair.1 items fresh
  small : state.provider.length < 0x400000
  size : Cell s t.external 8 (word pair.1.length)
  ptr : gpr t 12 = batchPtr
  cap : gpr t 14 = word (spaceLeft state.provider.length)
  count : memLoad t.external 0x100466730 32 = word32 (state.provider.length + 1)
  bytes : Resident t.external providerPtr (state.provider ++ [44])
  data : Decode.FunctionData t.external raw pair
  input : gpr t 7 = Routine.receive.input
  len : gpr t 6 = word raw.length
  dst : gpr t 2 = bump providerPtr (state.provider.length + 1)
  avail : gpr t 1 = word (spaceLeft state.provider.length)

section
variable [Separate σ] [StackModel σ]

theorem certWriter (hh : HistoryRun σ) (h : CertWriter s t state raw pair items fresh) (args : Entry .receive s state raw)
    (fit : raw.length ≤ 0x400000) (l : Decode.Loaded s.external) :
    ∃ u, CertFragment s u state pair items fresh := by
  obtain ⟨a,w⟩ := step2f01 h.toSite h.push
  obtain ⟨loaded,room,_,target,delta⟩ := decoderPush h.toCertGuarded.toGuarded w.toPushed l
  have sp := depth h.toWork
  have loc := below h.toWork
  have push := h.room.push (by decide)
  have addrSP := congrArg BitVec.toNat w.sp
  unfold Space at sp
  have small := h.small
  have locA : gpr a 7 = Routine.receive.input := (w.keep 7 (by decide)).trans h.input
  have locB : gpr a 2 = bump providerPtr (state.provider.length+1) := (w.keep 2 (by decide)).trans h.dst
  have pos : (gpr a 2).toNat = 0x100466740 + (state.provider.length+1) := by
    rw [locB]; exact addr _ _ (by change 0x100466740 + _ < _; omega)
  have cap : (dword a 1).toNat = spaceLeft state.provider.length := by
    have k : spaceLeft state.provider.length < 2^32 := by unfold spaceLeft; omega
    rw [dword,w.keep 1 (by decide),h.avail,shrink32 k,natWord32 k]
  have site : Binary.Site Decode.historyCode a 0x3fbe :=
    ⟨w.ready,w.rip,h.wide,loaded.code Decode.historyFound⟩
  have callArgs : Decode.HistoryArgs a :=
    ⟨loaded,room,target,locA,by omega,by rw [cap]; unfold spaceLeft; omega⟩
  have data := h.data.transport (toDecoder delta (by unfold Below; intros; omega))
    (by unfold Below; intros; omega)
  have input : Resident a.external (gpr a 7) raw := by
    rw [locA]
    exact delta.bytes (h.toWork.input args fit).data (by change 0x100fe7db0 + _ ≤ _; omega)
      (by intro j _ hi; change j < 0x100fe7db0 + _ at hi; unfold Below; omega)
  have len : raw.length = (dword a 6).toNat := by
    rw [dword,w.keep 6 (by decide),h.len,shrink32 args.size,natWord32 args.size]
  have ra : stackTop a = pcAt 0x2f06 := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [w.sp,w.slot]
  have execute := hh data h.ledger.nonempty site callArgs input len ra
  rw [cap] at execute
  obtain ⟨u,ret,trace⟩ := execute
  have limit := ret.size
  rw [cap] at limit
  have exactSpace : spaceLeft state.provider.length = 0x3fffff - state.provider.length := rfl
  have change : Delta t.external u.external (Writing s state.provider.length) := by
    refine (delta.widen (by unfold Below Writing; intros; omega)).trans ?_
    exact fromDecoder (ret.delta.widen (by
      unfold Decode.HistoryWrites Decode.Spills Decode.SpanAt Writing
      intros; omega)) (by unfold Writing; intros; omega)
  have call : CertCallResult code t u 0x2f06 (Writing s state.provider.length) :=
    ⟨decoderBack h.toCertGuarded.toGuarded w.toPushed ret.result change,.cons w.cert trace⟩
  have hu := h.toCertGuarded.later (h.toCertWork.call call (by
    intro j v
    change ((stackPtr s).toNat - 2304 ≤ j ∧ j < (stackPtr s).toNat - 48) ∨ (0x100166694 ≤ j ∧ j < 0x100de79a4)
    unfold Writing at v; omega) (change.zeroWord (by unfold Free Writing; intros; omega))) change (by unfold Free Writing; intros; omega)
  have init : providerPtr.toNat = 0x100466740 := rfl
  have size : (state.provider ++ [44]).length = state.provider.length + 1 := by rw [List.length_append]; rfl
  have front := change.bytes h.bytes (by rw [size]; omega)
    (by rw [size]; unfold Writing; intros; omega)
  have bytes := ret.bytes
  rw [locB,← size] at bytes
  refine ⟨u,hu,h.ledger.move change (by unfold Free Writing; intros; omega)
    (by unfold Free Writing; intros; omega),small,
    h.size.move change (depth h.toWork) (by unfold Free Writing; intros; omega),
    (call.saved 12 (by decide)).trans h.ptr,(call.saved 14 (by decide)).trans h.cap,ret.result.value,
    (change.load _ _ (by decide) (by
      change Free (Writing s state.provider.length) 0x100466730 0x100466734
      unfold Free Writing; intros; omega)).trans h.count,?_⟩
  have full := front.append bytes
  rw [List.append_assoc] at full
  exact full

end

variable [Separate σ]

theorem certComma (h : CertGuarded .receive code s t 0x2ed4)
    (ok : Complete s t.external state raw pair items fresh) (ptr : gpr t 12 = batchPtr)
    (len : gpr t 6 = word raw.length) (used : gpr t 0 = word state.provider.length)
    (space : state.provider.length < 0x400000) :
    ∃ u, CertWriter s u state raw pair items fresh := by
  obtain ⟨a,pa,ga⟩ := step2ed4 (CertCursor.start h.toSite)
  have ha := h.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have valid : Writable 0x100466730 4 := .inl (by decide)
  obtain ⟨b,w⟩ := step2ed8 ha.toSite (ha.saved.live.write valid)
  obtain ⟨hb,db,vb⟩ := ha.store w valid
    (by intro j f; right; change 0x100466730 ≤ j ∧ j < 0x100466734 at f
        change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by decide)
  have cnt : memLoad b.external 0x100466730 32 = word32 (state.provider.length+1) := by
    rw [vb (by decide) (by decide),dword,ga,used]
    change (word state.provider.length + 1).setWidth 32 = _
    have eq : word state.provider.length + 1 = word (state.provider.length+1) :=
      (BitVec.ofNat_add ..).symm
    rw [eq,shrink32 (by omega)]
  obtain ⟨c,pc,gc⟩ := step2ede (CertCursor.start hb.toSite)
  have hc := hb.move pc (by rw [gc]; rfl) (by rw [gc]; rfl)
  have place : gpr c 0 + (gpr c 1 <<< (0 : Nat)) + 0 = bump providerPtr state.provider.length := by
    rw [BitVec.shiftLeft_zero,noOffset,gc,w.regs,ga]
    change gpr t 0 + providerPtr = _
    rw [used,BitVec.add_comm]; rfl
  have pos : (bump providerPtr state.provider.length).toNat = 0x100466740 + state.provider.length :=
    addr _ _ (by change 0x100466740 + _ < _; omega)
  have wr : Writable (bump providerPtr state.provider.length) 1 := .inl (by omega)
  obtain ⟨d,wd⟩ := step2ee5 hc.toSite (by rw [place]; exact hc.saved.live.write wr)
  rw [place] at wd
  obtain ⟨hd,dd,_⟩ := hc.store wd wr (by
    intro j f; right; unfold Span at f
    change 0x100166694 ≤ j ∧ j < 0x100de79a4; omega) (by omega)
  have one : Resident d.external (bump providerPtr state.provider.length) [44] := by
    rw [wd.mem]; exact hc.saved.live.singleton _ 44 wr
  have old : memLoad d.external 0x100466730 32 = word32 (state.provider.length+1) := by
    rw [dd.load _ _ (by decide) (by
      intro j lo hi; change j < 0x100466734 at hi; unfold Span; omega),pc.mem,cnt]
  let affected := fun j => (0x100466730 ≤ j ∧ j < 0x100466734) ∨ j = 0x100466740 + state.provider.length
  have delta : Delta t.external d.external affected := by
    rw [← pa.mem]
    refine (db.widen (by intro j f; left; exact f)).trans ?_
    rw [← pc.mem]
    exact dd.widen (by intro j f; right; unfold Span at f; omega)
  have sp := depth h.toWork
  have depthOK := sp
  unfold Space at depthOK
  have pos0 : providerPtr.toNat = 0x100466740 := rfl
  have bytes := (delta.bytes ok.hist.data (by omega)
    (by unfold affected; intros; omega)).append one
  have init := ok.src.move delta sp (by unfold Free affected; intros; omega)
  obtain ⟨e,pe,ge⟩ := step2ee9 (CertCursor.start hd.toSite)
  obtain ⟨f,pf,gf⟩ := step2eec pe
  obtain ⟨g,pg,gg⟩ := step2ef3 pf
  obtain ⟨q,pq,gq⟩ := step2ef7 pg
  have hq := hd.move pq (by rw [gq,gg,gf,ge]; rfl) (by rw [gq,gg,gf,ge]; rfl)
  obtain ⟨r,pr,gr⟩ := step2efa pq (by rw [addr10 hq.toWork]; exact slotRead hq.toWork 10)
  obtain ⟨u,pu,gu⟩ := step2efe pr
  have hu := hd.move pu (by rw [gu,gr,gq,gg,gf,ge]; rfl) (by rw [gu,gr,gq,gg,gf,ge]; rfl)
  have k : dword d 0 = word32 state.provider.length := by
    rw [dword,wd.regs,gc,w.regs,ga]
    change (gpr t 0).setWidth 32 = _
    rw [used,shrink32 (by omega)]
  have val : gpr r 14 = word (spaceLeft state.provider.length) := by
    have n : dword e 14 = word32 state.provider.length := by rw [dword,ge,k]; exact low32 _
    rw [gr,gq,gg,gf,n,spaceXor space]
    exact widen32 (by unfold spaceLeft; omega)
  refine ⟨u,hu,pu.mem.symm ▸ ok.ledger.move delta (by unfold Free affected; intros; omega)
    (by unfold Free affected; intros; omega),space,
    pu.mem.symm ▸ ok.size.move delta sp (by unfold Free affected; intros; omega),
    ?_,by rw [gu]; exact val,pu.mem.symm ▸ old,pu.mem.symm ▸ bytes,
    pu.mem.symm ▸ ok.data.transport (toDecoder delta (by unfold affected; intros; omega))
      (by unfold affected; intros; omega),?_,?_,?_,?_⟩
  · rw [gu,gr,gq,gg,gf,ge,wd.regs,gc,w.regs,ga]; exact ptr
  · rw [gu,gr,addr10 hq.toWork,pq.mem]; exact init
  · rw [gu,gr,gq,gg,gf,ge,wd.regs,gc,w.regs,ga]; exact len
  · rw [gu,gr,gq,gg,gf,ge,wd.regs,bump_add]
    change gpr c 0 + (gpr c 1 <<< (0 : Nat)) + 0 + 1 = _
    rw [place]; rfl
  rw [gu,dword,val,shrink32 (by unfold spaceLeft; omega)]
  exact widen32 (by unfold spaceLeft; omega)

variable [StackModel σ]

theorem certCapacity (hh : HistoryRun σ) (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000)
    (l : Decode.Loaded s.external) (h : CertGuarded .receive code s t 0x2ec6)
    (ok : Complete s t.external state raw pair items fresh) (ptr : gpr t 12 = batchPtr)
    (len : gpr t 6 = word raw.length) :
    Observed s state pair (if pair.2 ≠ [] ∧ state.provider.length + 1 + pair.2.length ≤ 4 * replyMax
      then nextState state pair items fresh else close state) (Eligible state pair items) := by
  obtain ⟨a,pa,ga⟩ := step2ec6 (CertCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb,fb⟩ := step2ecc pa
  obtain ⟨c,pc,gc⟩ := step2ed2 pb
  have bound := ok.hist.small
  have used : gpr a 0 = word state.provider.length := by
    rw [ga,ok.hist.count]; exact widen32 (by omega)
  rw [fb,used,Controller.natWord (by omega)] at pc
  have hc := h.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases space : state.provider.length ≤ 0x3fffff
  case neg =>
    rw [decide_eq_false space] at hc
    rw [ite_eq_right (fun yes => by
      have lim : state.provider.length + 1 + pair.2.length ≤ 0x400000 := yes.2
      omega)]
    refine Observed.skip (certReject hc) ?_
    intro permitted
    have := permitted.2.2
    omega
  rw [decide_eq_true space] at hc
  obtain ⟨d,hw⟩ := certComma (state := state) (raw := raw) (pair := pair) (items := items) (fresh := fresh) hc (pc.mem.symm ▸ ok)
    (by rw [gc,gb,ga]; exact ptr) (by rw [gc,gb,ga]; exact len) (by rw [gc,gb,used]) (by omega)
  obtain ⟨u,hu⟩ := certWriter hh hw args fit l
  exact certFragmentResult hu

theorem certRoute (hh : HistoryRun σ) (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000)
    (l : Decode.Loaded s.external) (h : CertGuarded .receive code s t 0x2eb2)
    (ok : Complete s t.external state raw pair items fresh) (ptr : gpr t 12 = batchPtr)
    (len : gpr t 6 = word raw.length) (count : Count s t.external (commands items).length) :
    Observed s state pair (outcome state pair items fresh) (Eligible state pair items) := by
  obtain ⟨a,pa,ga⟩ := step2eb2 (CertCursor.start h.toSite) (by
    rw [addrCount h.toWork]; exact h.saved.live.read (.inl (h.slot (commandOK h.toWork))))
  obtain ⟨b,pb,gb,fb⟩ := step2eb5 pa
  obtain ⟨c,pc,gc⟩ := step2eb7 pb
  have eq : dword a 0 = word32 (commands items).length := by
    unfold Count at count
    rw [dword,ga,addrCount h.toWork,count]; exact low32 _
  have test := emptyTest ok.ledger.pending.small
  rw [fb,eq,test] at pc
  have hc := h.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  have ready : Complete s c.external state raw pair items fresh := pc.mem.symm ▸ ok
  have val : dword c 0 = word32 (commands items).length := by rw [dword,gc,gb]; exact eq
  have base : gpr c 12 = batchPtr := by rw [gc,gb,ga]; exact ptr
  have size : gpr c 6 = word raw.length := by rw [gc,gb,ga]; exact len
  rw [outcome]
  split
  next no =>
    rw [ite_eq_left no] at hc
    obtain ⟨d,pd,gd,fd⟩ := step2ec2 (CertCursor.start hc.toSite)
    obtain ⟨e,pe,ge⟩ := step2ec4 pd
    rw [fd,val,test,ite_eq_left no] at pe
    refine Observed.skip ?_ (fun permitted => Bool.noConfusion (no.symm.trans permitted.1))
    exact certFinishDone (hc.same pe (ge.trans gd)) (pe.mem.symm ▸ ready.ledger)
      (by rw [ge,gd,base]) (pe.mem.symm ▸ ready.size)
  next yes =>
    rw [ite_eq_right yes] at hc
    obtain ⟨d,pd,gd,fd⟩ := step2eb9 (CertCursor.start hc.toSite) (hc.saved.live.read (.inl (.inl (by decide))))
    obtain ⟨e,pe,ge⟩ := step2ec0 pd
    rw [fd,ready.ledger.commandSeen yes] at pe
    have he := hc.same pe (ge.trans gd)
    obtain ⟨f,pf,gf,ff⟩ := step2ec2 (CertCursor.start he.toSite)
    obtain ⟨u,pu,gu⟩ := step2ec4 pf
    have ev : dword e 0 = word32 (commands items).length := by rw [dword,ge,gd]; exact val
    rw [ff,ev,test,ite_eq_right yes] at pu
    exact certCapacity hh args fit l (he.same pu (gu.trans gf)) (pu.mem.symm ▸ pe.mem.symm ▸ ready)
      (by rw [gu,gf,ge,gd,base]) (by rw [gu,gf,ge,gd,size])

theorem certConclude (hh : HistoryRun σ) (args : Entry .receive s state raw) (fit : raw.length ≤ 0x400000)
    (l : Decode.Loaded s.external) (h : CertGuarded .receive code s t 0x2e9d)
    (ok : Complete s t.external state raw pair items fresh) (ptr : gpr t 12 = batchPtr)
    (len : Cell s t.external 11 (word raw.length)) (count : Count s t.external (commands items).length)
    (index : gpr t 6 = gpr t 1) (offset : gpr t 13 = gpr t 15) :
    Observed s state pair (outcome state pair items fresh) (Eligible state pair items) := by
  obtain ⟨a,pa,ga⟩ := step2e9d (CertCursor.start h.toSite)
  obtain ⟨b,pb,gb,fb⟩ := step2e9f pa
  obtain ⟨c,pc,gc⟩ := step2ea2 pb
  have eq : gpr a 6 = gpr a 1 := by rw [ga]; exact index
  rw [fb,eq,decide_eq_false (Nat.lt_irrefl _)] at pc
  obtain ⟨d,pd,gd⟩ := step2ea4 pc
  obtain ⟨e,pe,ge,fe⟩ := step2ea9 pd
  have he := h.move pe (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  obtain ⟨f,pf,gf,ff⟩ := step2eac pe (by rw [addr11 he.toWork]; exact slotRead he.toWork 11)
  obtain ⟨u,pu,gu⟩ := step2eb0 pf
  have same : dword d 13 = dword d 15 := by
    rw [dword,dword,gd,gc,gb,ga]; exact congrArg (BitVec.setWidth 32) offset
  rw [ff,fe,same,beq_self_eq_true] at pu
  have hu := h.move pu (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl) (by rw [gu,gf,ge,gd,gc,gb,ga]; rfl)
  exact certRoute hh args fit l hu (pu.mem.symm ▸ ok) (by rw [gu,gf,ge,gd,gc,gb,ga]; exact ptr)
    (by rw [gu,gf,addr11 he.toWork,pe.mem]; exact len) (pu.mem.symm ▸ count)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Replay
