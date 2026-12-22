import Harness.Proofs.ProcessHighDeliverProtectedReturn
import Harness.Proofs.ServiceHistoryDelivery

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

theorem certPutCell [Separate σ] (h : ProtectedGuarded .receive code s t pc) (i : Nat)
    (w : CertPut t u j (slotSP s i) x) (valid : Slot i := by decide)
    (dest : PrivatePC (pcAt j) := by decide) :
    ProtectedGuarded .receive code s u j ∧ Cell s u.external i x ∧
      Delta t.external u.external (fun k => (stackPtr s).toNat - i*8 ≤ k ∧ k < (stackPtr s).toNat - i*8 + 8) := by
  obtain ⟨hu,d,v⟩ := h.localStore w (slotOK h.toWork i valid) (dest := dest)
  unfold Span at d
  rw [slotPos h.toWork i valid] at d
  exact ⟨hu,v,d⟩

structure ProtectedHeader (s t : X86.State σ) (state : History.State) (raw : Bytes) : Prop
    extends ProtectedGuarded .receive code s t 0x2bee where
  fields : state.mode = .awaiting → Fields t.external state
  src : Cell s t.external 10 Routine.receive.input
  len : gpr t 3 = word raw.length
  mode : dword t 1 = state.mode.word

structure ProtectedReady (s t : X86.State σ) (state : History.State) (raw : Bytes) : Prop
    extends ProtectedGuarded .receive code s t 0x2c10 where
  active : state.mode = .awaiting
  size : fits (4*replyMax) raw.length
  fields : Fields t.external state
  src : Cell s t.external 10 Routine.receive.input
  len : gpr t 3 = word raw.length

section
variable [StackModel σ]

theorem certHeader [Separate σ] (site : Binary.Site code s 0x2bc7)
    (args : Entry .receive s state raw) (safe : SafeReturn (stackTop s))
    (away : PrivatePC (stackTop s)) : ∃ t, ProtectedHeader s t state raw := by
  obtain ⟨a,ha,bp⟩ := saveFrame site args.start
  obtain ⟨b,pb,gb⟩ := step2bd4 (PrivateCursor.start ha.toSite)
  have hb := protectedEnter args found ha pb (by rw [gb,localSP]; exact congrArg (· - 0x38) ha.sp)
    (by rw [gb]; exact bp) safe away
  have sp := depth hb.toWork
  have pos := slotPos hb.toWork 10
  unfold Space at sp
  have rep := args.rep.move ha.delta (by unfold Free Spilled; intros; omega)
  obtain ⟨c,pc,gc⟩ := step2bd8 (PrivateCursor.start hb.toSite)
  have hc := hb.move pc (by rw [gc]; rfl) (by rw [gc]; rfl)
  have ln : dword b 6 = word32 raw.length := by
    rw [dword,gb]
    change (gpr a 6).setWidth 32 = _
    rw [ha.keep 6 (by decide) (by decide)]; exact args.len
  have ptr : gpr c 7 = Routine.receive.input := by
    rw [gc,gb]; exact (ha.keep 7 (by decide) (by decide)).trans args.ptr
  obtain ⟨d,w⟩ := step2bda hc.toSite (by rw [addr10 hc.toWork]; exact slotWrite hc.toWork 10)
  rw [addr10 hc.toWork,ptr] at w
  have loc := slotOK hc.toWork 10
  obtain ⟨hd,chg,val⟩ := hc.store w (hc.slot loc)
    (by intro i f; left; change (stackPtr s).toNat - 2304 ≤ i ∧ _; unfold Span at f; omega)
  have data : Rep c.external state := by rw [pc.mem,pb.mem]; exact rep
  have old := data.move chg (by unfold Free Span; intros; omega)
  obtain ⟨e,pe,ge⟩ := step2bde (PrivateCursor.start hd.toSite) (hd.saved.live.read (.inl (.inl (by decide))))
  have he := hd.move pe (by rw [ge]; rfl) (by rw [ge]; rfl)
  have ok : Writable 0x100166694 4 := .inl (by decide)
  obtain ⟨t,z⟩ := step2be4 he.toSite (he.saved.live.write ok)
  obtain ⟨ht,diff,stop⟩ := he.store z ok
    (by intro i f; right; change 0x100166694 ≤ i ∧ i < 0x100de79a4
        change 0x100166694 ≤ i ∧ i < 0x100166698 at f; omega)
  have ch : Delta e.external t.external (fun i => 0x100166694 ≤ i ∧ i < 0x100166698) := diff
  refine ⟨t,⟨ht,stop (by decide) (by decide)⟩,?_,?_,?_,?_⟩
  · intro mode
    have live := old.fields (by simp [mode]) (by simp [mode])
    rw [← pe.mem] at live
    exact live.move ch (by unfold Free; intros; omega)
  · have src : Cell s e.external 10 Routine.receive.input := by
      rw [Cell,pe.mem]; exact val (by decide) (by decide)
    exact src.move ch (depth ht.toWork) (by unfold Free; intros; omega)
  · rw [z.regs,ge,w.regs,gc,ln,widen32 args.size]; rfl
  have mode : memLoad d.external 0x100166694 32 = state.mode.word := old.state
  rw [dword,z.regs,ge,mode]; exact low32 _

theorem certScreen (h : ProtectedHeader s t state raw) (sz : raw.length < 2^32) (fn : Decoder) :
    ProtectedReturns .receive s (reply fn state raw) ∨ ∃ u, ProtectedReady s u state raw := by
  obtain ⟨a,pa,ga⟩ := step2bee (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2bf4 pa
  obtain ⟨c,pc,gc⟩ := step2bf6 pb
  obtain ⟨d,pd,gd,fd⟩ := step2bfb pc
  obtain ⟨e,pe,ge⟩ := step2c01 pd
  have n : dword c 6 = (word raw.length + 0xffffffffffbfffff).setWidth 32 := by
    rw [dword,gc,gb,ga,h.len]; exact low32 _
  rw [fd,n] at pe
  simp only [decide_eq_true_eq,responseGuard sz] at pe
  have he := h.toProtectedGuarded.move pe (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  have zero : gpr e 0 = 0 := by rw [ge,gd,gc]; rfl
  have none : gpr e 2 = 0 := by rw [ge,gd,gc,gb,BitVec.xor_self]; rfl
  by_cases fit : fits (4*replyMax) raw.length
  case neg =>
    rw [ite_eq_left fit] at he
    rw [reply,ite_eq_right (fun ok => fit ok.2)]
    exact .inl (certRejectBoth he zero none)
  rw [ite_eq_right (fun no => no fit)] at he
  obtain ⟨f,pf,gf,ff⟩ := step2c07 (PrivateCursor.start he.toSite)
  obtain ⟨u,pu,gu⟩ := step2c0a pf
  have old : dword e 1 = state.mode.word := by rw [dword,ge,gd,gc,gb,ga]; exact h.mode
  rw [ff,old] at pu
  simp only [awaiting] at pu
  have hu := he.same pu (gu.trans gf)
  by_cases active : state.mode = .awaiting
  case neg =>
    rw [ite_eq_left active] at hu
    rw [reply,ite_eq_right (fun ok => active ok.1)]
    exact .inl (certRejectBoth hu (by rw [gu,gf,zero]) (by rw [gu,gf,none]))
  rw [ite_eq_right (fun no => no active)] at hu
  refine .inr ⟨u,hu,active,fit,?_,?_,?_⟩
  · rw [pu.mem,pe.mem]; exact h.fields active
  · rw [pu.mem,pe.mem]; exact h.src
  rw [gu,gf,ge,gd,gc,gb,ga]; exact h.len

end

structure ProtectedInvoke (s t a : X86.State σ) (state : History.State) (raw : Bytes) : Prop
    extends ProtectedGuarded .receive code s t 0x2c27 where
  active : state.mode = .awaiting
  size : fits (4*replyMax) raw.length
  fields : Fields t.external state
  src : Cell s t.external 10 Routine.receive.input
  len : gpr t 3 = word raw.length
  batch : gpr t 12 = batchPtr
  pushCall : CertPush t a 0x3040 (pcAt 0x2c2c)
  pushed : Delta t.external a.external (Below t 8)
  site : Binary.Site Decode.entryCode a 0x3040
  args : Decode.ReplyArgs a
  ro : Decode.Constants a.external
  inputBytes : Resident a.external Decode.rawBase raw
  length : raw.length = (dword a 6).toNat

structure ProtectedDecodedAt (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) : Prop extends ProtectedGuarded .receive code s t 0x2c2c where
  fields : Fields t.external state
  src : Cell s t.external 10 Routine.receive.input
  len : gpr t 3 = word raw.length
  batch : gpr t 12 = batchPtr
  count : gpr t 0 = word pair.1.length
  small : pair.1.length ≤ 0x100000
  bytes : Resident t.external batchPtr pair.1
  data : Decode.FunctionData t.external raw pair

section
variable [Separate σ]

theorem certInvoke [StackModel σ] (h : ProtectedReady s t state raw) (args : Entry .receive s state raw)
    (l : Decode.Loaded s.external) : ∃ u a, ProtectedInvoke s u a state raw := by
  obtain ⟨b,pb,gb⟩ := step2c10 (PrivateCursor.start h.toSite)
  obtain ⟨c,pc,gc⟩ := step2c17 pb
  have hc := h.toProtectedGuarded.move pc (by rw [gc,gb]; rfl) (by rw [gc,gb]; rfl)
  obtain ⟨d,pd,gd⟩ := step2c1e pc (by rw [addr10 hc.toWork]; exact slotRead hc.toWork 10)
  obtain ⟨e,pe,ge⟩ := step2c22 pd
  obtain ⟨u,pu,gu⟩ := step2c24 pe
  have hu := h.toProtectedGuarded.move pu (by rw [gu,ge,gd,gc,gb]; rfl) (by rw [gu,ge,gd,gc,gb]; rfl)
  obtain ⟨a,w⟩ := step2c27 hu.toSite hu.push
  obtain ⟨loaded,room,low,target,delta⟩ := decoderPush hu.toGuarded w.toPushed l
  have loc := h.src
  unfold Cell at loc
  have sp := hu.room
  unfold Space at sp
  have batch : gpr u 12 = batchPtr := by rw [gu,ge,gd,gc]; rfl
  have label : gpr a 2 = Decode.modelBase := by rw [w.keep 2 (by decide),gu,ge,gd,gc,gb]; rfl
  have ptr : gpr a 7 = Decode.rawBase := by
    rw [w.keep 7 (by decide),gu,ge,gd,addr10 hc.toWork,pc.mem,loc]; rfl
  have out : gpr a 1 = Decode.batchBase := by rw [w.keep 1 (by decide),gu,ge,gd,gc]; rfl
  refine ⟨u,a,hu,h.active,h.size,pu.mem.symm ▸ h.fields,pu.mem.symm ▸ h.src,
    by rw [gu,ge,gd,gc,gb]; exact h.len,batch,w,delta,
    ⟨w.ready,w.rip,hu.wide,loaded.code Decode.entryFound⟩,
    ⟨loaded,room,low,target,ptr,label,out⟩,?_,?_,?_⟩
  · exact decoderConstants ((hu.constants args.ro).move delta (by unfold Below; intros; omega))
      (delta.live hu.saved.live)
  · have data : Resident u.external Decode.rawBase raw := (hu.input args h.size.2).data
    have small : raw.length ≤ 0x400000 := h.size.2
    exact delta.bytes data (by change 0x100fe7db0 + _ ≤ _; omega)
      (by intro j _ hi; change j < 0x100fe7db0 + _ at hi; unfold Below; omega)
  have n : dword d 3 = word32 raw.length := by
    rw [dword,gd,gc,gb]; change (gpr t 3).setWidth 32 = _; rw [h.len,shrink32 args.size]
  rw [dword,w.keep 6 (by decide),gu,ge,n]
  change raw.length = (((Controller.word32 raw.length).setWidth 64).setWidth 32).toNat
  rw [low32,natWord32 args.size]

theorem certStart [StackModel σ] (site : Binary.Site code s 0x2bc7) (args : Entry .receive s state raw)
    (l : Decode.Loaded s.external) (fn : Decoder) (safe : SafeReturn (stackTop s))
    (away : PrivatePC (stackTop s)) :
    ProtectedReturns .receive s (reply fn state raw) ∨ ∃ t a, ProtectedInvoke s t a state raw := by
  obtain ⟨t,h⟩ := certHeader site args safe away
  rcases certScreen h args.size fn with done | ⟨u,p⟩
  · exact .inl done
  exact .inr (certInvoke p args l)

omit [Separate σ] in
theorem ProtectedInvoke.sentinel (h : ProtectedInvoke s t a state raw) (zero : Decode.Sentinel s.external) :
    Decode.Sentinel a.external := by
  have r := h.room
  unfold Space at r
  exact h.pushed.zeroWord (by unfold Free Below; intros; omega) (h.keepZero zero)

theorem ProtectedInvoke.resume (h : ProtectedInvoke s t a state raw)
    (ret : Decode.ReplyDone a u pair.1) (data : Decode.FunctionData u.external raw pair)
    (trace : ProtectedWalk a u) :
    ProtectedDecodedAt s u state raw pair := by
  have sp := depth h.toWork
  have loc := below h.toWork
  have push := h.room.push (by decide)
  have addr := congrArg BitVec.toNat h.pushCall.sp
  have bound := ret.size
  unfold Space at sp
  have change : Delta t.external u.external (ResponseWrites s) := by
    refine (h.pushed.widen (by unfold Below ResponseWrites; intros; omega)).trans ?_
    exact fromDecoder (ret.delta.widen (by unfold Decode.ReplyWrites Decode.Spills ResponseWrites; intros; omega))
      (by unfold ResponseWrites; intros; omega)
  have call : ProtectedCallResult code t u 0x2c2c (ResponseWrites s) :=
    ⟨decoderBack h.toProtectedGuarded.toGuarded h.pushCall.toPushed ret.result change,
      (h.pushCall.secure h.room).join trace⟩
  have hu := h.toProtectedGuarded.later (h.toProtectedWork.call call (by
    intro j v
    change ((stackPtr s).toNat - 2304 ≤ j ∧ j < (stackPtr s).toNat - 48) ∨ (0x100166694 ≤ j ∧ j < 0x100de79a4)
    unfold ResponseWrites at v; omega) (fun zero =>
      ret.sentinel (h.pushed.zeroWord (by unfold Free Below; intros; omega) zero))) change (by unfold Free ResponseWrites; intros; omega)
  have size := h.fields.hist.small
  refine ⟨hu,?_,h.src.move change (depth h.toWork) (by unfold Free ResponseWrites; intros; omega),
    (call.saved 3 (by decide)).trans h.len,(call.saved 12 (by decide)).trans h.batch,
    ret.result.value,ret.size,ret.bytes,data⟩
  refine ⟨?_,?_,?_,?_,h.fields.first⟩
  · exact h.fields.proj.move change (by unfold Free ResponseWrites; intros; omega)
  · exact h.fields.hist.move change (by unfold Free ResponseWrites; intros; omega)
  · exact h.fields.seen.move change (by unfold Free ResponseWrites; intros; omega)
  intro items bad; rw [h.active] at bad; cases bad

end

structure ProtectedBegin (s t : X86.State σ) (state : History.State) (raw : Bytes)
    (pair : Bytes × Bytes) (items : List Item) : Prop
    extends ProtectedGuarded .receive code s t 0x2c5e where
  fields : Fields t.external state
  src : Cell s t.external 10 Routine.receive.input
  len : gpr t 3 = word raw.length
  batch : gpr t 12 = batchPtr
  size : gpr t 6 = word pair.1.length
  bytes : Resident t.external batchPtr pair.1
  data : Decode.FunctionData t.external raw pair
  wire : pair.1 = serialize items
  valid : ValidBatch [] items
  parse : readItems pair.1 = some items

theorem certBatch [StackModel σ] (h : ProtectedDecodedAt s t state raw pair) :
    ProtectedReturns .receive s (deliver state pair.1 pair.2) ∨
    ∃ u items, ProtectedBegin s u state raw pair items := by
  obtain ⟨a,pa,ga⟩ := step2c2c (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2c2e pa
  obtain ⟨c,pc,gc⟩ := step2c34 pb
  obtain ⟨d,pd,gd,fd⟩ := step2c36 pc
  obtain ⟨e,pe,ge⟩ := step2c3c pd
  have small : pair.1.length < 2^32 := by have := h.small; omega
  have count : gpr a 6 = word pair.1.length := by
    rw [ga,dword,h.count,shrink32 small]; exact widen32 small
  have n : dword c 1 = (word pair.1.length + 0xffffffffffefffff).setWidth 32 := by
    rw [dword,gc,gb,count]; exact low32 _
  rw [fd,n] at pe
  simp only [decide_eq_true_eq,batchGuard small] at pe
  have he := h.toProtectedGuarded.move pe (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  by_cases fit : fits replyMax pair.1.length
  case neg =>
    rw [ite_eq_left fit] at he
    rw [deliver,ite_eq_right fit]
    exact .inl (certRejectPtr he (by rw [ge,gd,gc,BitVec.xor_self]; rfl))
  rw [ite_eq_right (fun no => no fit)] at he
  have nz : pair.1 ≠ [] := List.length_pos_iff.mp fit.1
  obtain ⟨answer,parsed,wire,_⟩ := h.data.decoded.success nz
  have valid := (decode_sound parsed).valid
  have lo := valid.1.1
  have hi : answer.items.length ≤ 8 := valid.1.2
  have mem := h.bytes
  rw [wire,Answer.body,serialize] at mem
  have val := resident8 mem 0 (by simp)
  rw [bump_zero] at val
  obtain ⟨f,pf,gf⟩ := step2c42 (PrivateCursor.start he.toSite) (he.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨g,pg,gg,fg⟩ := step2c48 pf
  obtain ⟨p,pp,gp⟩ := step2c4a pg
  have num : (octet f 1).toNat = answer.items.length := by
    rw [octet,gf,pe.mem]
    change ((mergeGPR 8 (memLoad t.external batchPtr 8) (gpr e 1)).setWidth 8).toNat = _
    rw [narrow,val]
    exact Nat.mod_eq_of_lt (by omega)
  have nonzero : (octet f 1 == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro eq; rw [eq] at num
    change 0 = _ at num; omega
  rw [fg,nonzero] at pp
  obtain ⟨q,pq,gq,fq⟩ := step2c50 pp
  obtain ⟨r,pr,gr⟩ := step2c53 pq
  have size : (octet p 1).toNat ≤ 8 := by rw [octet,gp,gg]; change (octet f 1).toNat ≤ 8; omega
  rw [fq,decide_eq_true size] at pr
  obtain ⟨u,pu,gu⟩ := step2c59 pr
  have hu := he.move pu (by rw [gu,gr,gq,gp,gg,gf]; rfl) (by rw [gu,gr,gq,gp,gg,gf]; rfl)
  have eq := pu.mem.trans pe.mem
  refine .inr ⟨u,answer.items,hu,eq.symm ▸ h.fields,eq.symm ▸ h.src,
    ?_,?_,?_,eq.symm ▸ h.bytes,eq.symm ▸ h.data,wire,valid,by rw [wire,readBatch parsed]⟩
  · rw [gu,gr,gq,gp,gg,gf,ge,gd,gc,gb,ga]; exact h.len
  · rw [gu,gr,gq,gp,gg,gf,ge,gd,gc,gb,ga]; exact h.batch
  rw [gu,gr,gq,gp,gg,gf,ge,gd,gc,gb]; exact count

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
