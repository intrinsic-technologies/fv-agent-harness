import Harness.Proofs.ProcessResultsStatHexLoad

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsArgs (slotSP)

variable {s a b t : CPU} {xs : Bytes} {ret k pc : Nat} {v : Word}

def cell (s : CPU) (ret : Nat) : Nat → Word
  | 0 => pcAt ret
  | 1 => gpr s 5
  | 2 => gpr s 14
  | _ => gpr s 3

structure Spilled (s a : CPU) (ret k : Nat) (xs : Bytes) : Prop where
  room : ToolsShared.Room s
  buf : PartialReply a xs
  sp : stackPtr a = slotSP s k
  frame : Changed s.external a.external (Spills s 6)
  slots : ∀ i, i < k → memLoad a.external (slotSP s (i+1)) 64 = cell s ret i

private theorem Spilled.writable (h : Spilled s a ret k xs) (small : k < 6) :
    DataWritable a (pushAddr a) 8 := by
  have eq : pushAddr a = slotSP s (k+1) := by rw [pushAddr,h.sp]; rfl
  have start := h.room.sp (k+1) small
  have room := h.room
  unfold ToolsShared.Room at room
  exact h.buf.image.write (.inr (by rw [eq]; omega))

private theorem Spilled.push (h : Spilled s a ret k xs)
    (p : ToolsTrace.SavedReg a b pc v) (small : k < 6) (value : v = cell s ret k) :
    Spilled s b ret (k+1) xs := by
  have eq : pushAddr a = slotSP s (k+1) := by rw [pushAddr,h.sp]; rfl
  have start := h.room.sp (k+1) small
  have room := h.room
  unfold ToolsShared.Room at room
  have write : Changed a.external b.external (SpanAt (slotSP s (k+1)) 8) := by
    rw [p.mem,eq]; exact change _ _ _ (by omega)
  refine ⟨h.room,h.buf.move write (by unfold SpanAt; intros; omega),p.sp.trans eq,
    h.frame.trans (write.widen (by unfold SpanAt Spills; intros; omega)),?_⟩
  intro i lt
  by_cases last : i = k
  · subst i
    rw [← eq,p.slot,value]
  have pos := h.room.sp (i+1) (by omega)
  rw [write.load _ _ (by omega) (by unfold SpanAt; intros; omega)]
  exact h.slots i (by omega)

private theorem Spilled.same (h : Spilled s a ret k xs) (mem : b.external = a.external)
    (sp : stackPtr b = stackPtr a) : Spilled s b ret k xs :=
  ⟨h.room,h.buf.same mem,sp.trans h.sp,by rw [mem]; exact h.frame,
    fun i hi => by rw [mem]; exact h.slots i hi⟩

structure Entered (s a t : CPU) (ret : Nat) (xs : Bytes) : Prop extends Spilled s t ret 4 xs where
  path : ToolsTrace.LocalPath region a t
  site : Binary.Site region t 0x14ff
  keep : Keep s t [4,5]

theorem enter (buf : PartialReply s xs) (room : ToolsShared.Room s) (one : gpr s 2 = 1)
    (call : ToolsTrace.Pushed s a 0x14f0 (pcAt ret)) : ∃ t, Entered s a t ret xs := by
  have init : Spilled s s ret 0 xs := ⟨room,buf,rfl,.refl,by intros; omega⟩
  have sa := init.push call.toSavedReg (by decide) rfl
  have ha : Binary.Site region a 0x14f0 := ⟨call.ready,call.rip,wide,sa.buf.image.code found⟩
  obtain ⟨b,pb,gb,next⟩ := pc14f0 ha.tracked ((call.keep 2 (by decide)).trans one)
  obtain ⟨c,pc,gc⟩ := pc14f2 pb next
  have sc := sa.same pc.mem (by change gpr c 4 = _; rw [gc,gb]; rfl)
  obtain ⟨d,pd⟩ := ToolsTrace.pushReg pc.toSite (sc.writable (by decide))
    0x14f9 5 1 (push_r64_effect_step_data 0x1000014f8 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000014f8 0x55 (by decide)) rfl rfl rfl
  have sd := sc.push pd (by decide) (by rw [gc,gb]; exact call.keep 5 (by decide))
  have hd : Binary.Site region d 0x14f9 := ⟨pd.ready,pd.rip,wide,sd.buf.image.code found⟩
  obtain ⟨e,pe,ge⟩ := pc14f9 hd.tracked
  have se := sd.same pe.mem (by change gpr e 4 = _; rw [ge]; rfl)
  obtain ⟨f,pf⟩ := ToolsTrace.pushReg pe.toSite (se.writable (by decide))
    0x14fe 14 2 (push_r64_rex_effect_step_data 0x1000014fc 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000014fc 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  have keep : Keep s e [4,5] := by
    intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    have rsp : j ∉ ([4] : List Reg) := by rw [List.mem_singleton]; exact ne.1
    rw [ge,setReg,ite_eq_right ne.2,pd.keep j rsp,gc,gb,call.keep j rsp]
  have sf := se.push pf (by decide) (keep 14 (by decide))
  have hf : Binary.Site region f 0x14fe := ⟨pf.ready,pf.rip,wide,sf.buf.image.code found⟩
  obtain ⟨t,pt⟩ := ToolsTrace.pushReg hf (sf.writable (by decide))
    0x14ff 3 1 (push_r64_effect_step_data 0x1000014fe 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000014fe 0x53 (by decide)) rfl rfl rfl
  have st := sf.push pt (by decide) ((pf.keep 3 (by decide)).trans (keep 3 (by decide)))
  have mc : Member region c := by rw [Member,pc.rip]; decide
  have me : Member region e := by rw [Member,pe.rip]; decide
  have mf : Member region f := by rw [Member,hf.rip]; decide
  refine ⟨t,st,pc.route.join (.cons mc pd.trace
    (pe.route.join (.cons me pf.trace (.cons mf pt.trace (.nil _))))),
    ⟨pt.ready,pt.rip,wide,st.buf.image.code found⟩,?_⟩
  intro j ne
  have rsp : j ∉ ([4] : List Reg) := fun bad => ne (by
    rw [List.mem_singleton] at bad
    subst j
    decide)
  rw [pt.keep j rsp,pf.keep j rsp,keep j ne]

end JobChannel.HTTPS.Agent.ProcessResults.Stat.Hex
