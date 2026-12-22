import Harness.Proofs.ProcessResultsPrologueSpec
import Harness.Proofs.ProcessResultsDeniedPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ProcessTools
open ToolsEffects (body18a0 body18a0Found)
open _root_.JobChannel.Harness

variable {s t : CPU} {f : Frame} {i : Nat} {pos bp : Word}

private def watched : List Word := [0x103feff78,0x103feff70,0x103feff60,0x103feff58,0x103feff50]

private def savedWord (s : CPU) (x : Word) :=
  if x = 0x103feff78 then pcAt 0x1be else
  if x = 0x103feff70 then gpr s 5 else
  if x = 0x103feff60 then gpr s 14 else
  if x = 0x103feff58 then gpr s 13 else gpr s 12

private theorem aligned {x : Word} (h : x ∈ watched) :
    x.toNat % 8 = 0 ∧ x.toNat+8 ≤ 2^64 := by
  simp only [watched,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private structure Saving (s t : CPU) (i : Nat) (pos bp : Word) : Prop where
  site : Binary.Site body18a0 t i
  path : ProcessTools.Path OffGate s t
  mem : Loaded t.external
  frame : Changed s.external t.external (SpanAt 0x103feff48 56)
  sp : stackPtr t = pos
  base : gpr t 5 = bp
  kept : Keep s t [4,5]
  slots : ∀ x ∈ watched, pos.toNat ≤ x.toNat → memLoad t.external x 64 = savedWord s x

private theorem Saving.push (h : Saving s t i pos bp) (j : Nat) (d : Reg) (len : Nat)
    {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := Mem) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := Mem) (pcAt i) len d))
    (base : pcAt body18a0.base + BitVec.ofNat 64 (i-body18a0.base) = pcAt i)
    (bytes : (body18a0.bytes.drop (i-body18a0.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (expected : pos-8 ∈ watched → gpr t d = savedWord s (pos-8))
    (bound : 0x103feff48 ≤ (pos-8).toNat ∧ (pos-8).toNat+8 = pos.toNat ∧
      pos.toNat ≤ 0x103feff80 ∧ pos.toNat % 8 = 0 := by decide)
    (off : pcAt i ≠ Harness.Spec.Headline.ToolIO.toolArgsReturnPC ∧
      pcAt i ≠ Harness.Spec.Headline.ToolIO.dispatchPC := by decide)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : ToolsTrace.operandAt i = .save := by kernel_rfl) :
    ∃ u, Saving s u j (pos-8) bp := by
  have addr : pushAddr t = pos-8 := by rw [pushAddr,h.sp]
  have room : DataWritable t (pushAddr t) 8 := h.mem.write (.inr (by rw [addr]; omega))
  obtain ⟨u,w⟩ := ToolsTrace.pushReg h.site room j d len run exactly base bytes dest raw flow access
  have delta : Changed t.external u.external (SpanAt (pos-8) 8) := by
    rw [w.mem,addr]
    exact change _ _ _ (by omega)
  have image := delta.live h.mem
  refine ⟨u,⟨w.ready,w.rip,wide,image.code body18a0Found⟩,
    h.path.join (.cons (by rw [OffGate,h.site.rip]; exact off) w.trace (.nil _)),image,
    h.frame.trans (delta.widen ?_),w.sp.trans addr,(w.keep 5 (by decide)).trans h.base,?_,?_⟩
  · have start : (0x103feff48 : Word).toNat = 0x103feff48 := rfl
    unfold SpanAt; intros; omega
  · intro x outside
    exact (w.keep x (fun eq => outside (List.mem_cons.mpr (.inl (List.mem_singleton.mp eq))))).trans (h.kept x outside)
  · intro x mem low
    by_cases same : x = pos-8
    · subst x
      have slot := w.slot
      rw [addr] at slot
      exact slot.trans (expected mem)
    have ne : x.toNat ≠ (pos-8).toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    have size := aligned mem
    have le : pos.toNat ≤ x.toNat := by omega
    exact (delta.load x 64 size.2 (by unfold SpanAt; intros; omega)).trans (h.slots x mem le)

private theorem BeforeInvoke.call (h : BeforeInvoke s f) :
    ∃ t, Saving s t 0x18a0 0x103feff78 (gpr s 5) := by
  have pos : Binary.Site ToolsElf.inputCode s 0x1b9 := ⟨h.ready,h.ip,wide,h.buf.image.code ToolsElf.inputFound⟩
  have addr : pushAddr s = 0x103feff78 := by rw [pushAddr,h.sp]; rfl
  obtain ⟨t,w⟩ := ToolsTrace.direct pos (h.buf.image.write (by rw [addr]; unfold Area; decide))
    0x18a0 0x1be 0x16e2 rfl rfl rfl rfl (by decide)
  have delta : Changed s.external t.external (SpanAt 0x103feff78 8) := by
    rw [w.mem,addr]
    exact change _ _ _ (by decide)
  have image := delta.live h.buf.image
  refine ⟨t,⟨w.ready,w.rip,wide,image.code body18a0Found⟩,
    .cons (by rw [OffGate,h.ip]; decide) w.trace (.nil _),image,delta.widen ?_,
    w.sp.trans addr,w.keep 5 (by decide),?_,?_⟩
  · change ∀ j, 0x103feff78 ≤ j ∧ j < 0x103feff78 + 8 →
      0x103feff48 ≤ j ∧ j < 0x103feff48 + 56
    omega
  · exact fun x ne => w.keep x (fun hit => ne (List.mem_cons.mpr (.inl (List.mem_singleton.mp hit))))
  · intro x mem low
    simp only [watched,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · have slot := w.slot
      rw [addr] at slot
      exact slot
    all_goals exfalso; revert low; decide

private theorem BeforeInvoke.save (h : BeforeInvoke s f) :
    ∃ t, Saving s t 0x18ad 0x103feff48 0x103feff70 := by
  obtain ⟨a,ha⟩ := h.call
  obtain ⟨b,hb⟩ := ha.push 0x18a1 5 1
    (push_r64_effect_step_data 0x1000018a0 0x55 (by decide))
    (push_r64_effect_exact_data 0x1000018a0 0x55 (by decide)) rfl rfl rfl (fun _ => ha.base)
  obtain ⟨c,p,step,e⟩ := execStep hb.site.tracked 0x18a4
    (mov_r64_r64_effect_step 0x1000018a1 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x1000018a1 0x48 0xe5 (by decide) (by decide))
    hb.site.rip rfl rfl rfl rfl
  have reg : gpr c = setReg (gpr b) 5 (gpr b 4) := written (t := c) (s := b) (d := 5)
    e.writes (fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)
  have hc : Saving s c 0x18a4 0x103feff70 0x103feff70 := by
    refine ⟨p.toSite,hb.path.join (.cons (by rw [OffGate,hb.site.rip]; decide) step (.nil _)),
      by rw [p.mem]; exact hb.mem,by rw [p.mem]; exact hb.frame,?_,?_,?_,?_⟩
    · change gpr c 4 = _
      rw [reg]; exact hb.sp
    · rw [reg]; exact hb.sp
    · intro x ne
      have diff : x ≠ 5 := fun eq => ne (by simp [eq])
      have same : gpr c x = gpr b x :=
        e.agrees.agree (.reg x) (by change _ ∉ [Component.reg 5,.rip]; simp; exact diff) rfl
      exact same.trans (hb.kept x ne)
    · rw [p.mem]; exact hb.slots
  obtain ⟨d,hd⟩ := hc.push 0x18a6 15 2
    (push_r64_rex_effect_step_data 0x1000018a4 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000018a4 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
    (by intro hit; exfalso; revert hit; decide)
  obtain ⟨e',he⟩ := hd.push 0x18a8 14 2
    (push_r64_rex_effect_step_data 0x1000018a6 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000018a6 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
    (fun _ => hd.kept 14 (by decide))
  obtain ⟨u,hu⟩ := he.push 0x18aa 13 2
    (push_r64_rex_effect_step_data 0x1000018a8 0x41 0x55 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000018a8 0x41 0x55 (by decide) (by decide)) rfl rfl rfl
    (fun _ => he.kept 13 (by decide))
  obtain ⟨v,hv⟩ := hu.push 0x18ac 12 2
    (push_r64_rex_effect_step_data 0x1000018aa 0x41 0x54 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x1000018aa 0x41 0x54 (by decide) (by decide)) rfl rfl rfl
    (fun _ => hu.kept 12 (by decide))
  exact hv.push 0x18ad 3 1
    (push_r64_effect_step_data 0x1000018ac 0x53 (by decide))
    (push_r64_effect_exact_data 0x1000018ac 0x53 (by decide)) rfl rfl rfl
    (by intro hit; exfalso; revert hit; decide)

theorem prologue : Prologue := by
  intro s f h
  obtain ⟨u,hu⟩ := h.save
  obtain ⟨t,p,step,e⟩ := execStep hu.site.tracked 0x18b4
    (sub_r64_imm32_effect_step 0x1000018ad 0x48 0xec 0x98 (by decide) (by decide) (by decide))
    (sub_r64_imm32_effect_exact 0x1000018ad 0x48 0xec 0x98 (by decide) (by decide) (by decide))
    hu.site.rip rfl rfl rfl rfl
  have reg : gpr t = setReg (gpr u) 4 (gpr u 4 - 0x98) := written (t := t) (s := u) (d := 4)
    e.writes (fun j ne =>
      e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 4,.flags,.rip]; simp; exact ne) rfl)
  have sp : stackPtr t = 0x103fefeb0 := by
    change gpr t 4 = _
    have prev : gpr u 4 = 0x103feff48 := hu.sp
    rw [reg,prev]; rfl
  have bp : gpr t 5 = 0x103feff70 := by rw [reg]; exact hu.base
  have delta : Changed s.external t.external (SpanAt 0x103feff48 56) := by rw [p.mem]; exact hu.frame
  have base : (0x103feff48 : Word).toNat = 0x103feff48 := rfl
  have out := h.buf.move (t := t) delta (by unfold SpanAt; intros; omega)
  have setup : AtSetup t f := by
    refine ⟨p.ready,p.rip,out.image,by rw [sp]; decide,by rw [sp]; decide,?_,?_,h.size,?_⟩
    · have keep : gpr t 7 = gpr s 7 := by rw [reg]; exact hu.kept 7 (by decide)
      rw [dword,keep]; exact h.tag
    · have keep : gpr t 6 = gpr s 6 := by rw [reg]; exact hu.kept 6 (by decide)
      rw [dword,keep]; exact h.len
    · have len : f.body.length ≤ 65536 := h.size
      have ptr : (0x10001c0d0 : Word).toNat = 0x10001c0d0 := rfl
      exact delta.bytes h.input (by omega) (by unfold SpanAt; intros; omega)
  have main : MainStack s := by
    refine ⟨?_,h.cap,?_⟩
    · rw [ToolsShared.Room,h.sp]; decide
    · rw [ToolsElf.headerAddr,h.bp]; decide
  refine ⟨t,hu.path.join (.cons (by rw [OffGate,hu.site.rip]; decide) step (.nil _)),
    setup,sp,bp,out,⟨main,h.flag,by rw [StackRoom,sp]; decide,by rw [sp,h.sp]; rfl,
    ?_,?_,?_,?_⟩,?_,delta⟩
  · rw [p.mem,sp]; exact hu.slots 0x103feff78 (by decide) (by decide)
  · rw [p.mem,sp]; exact hu.slots 0x103feff70 (by decide) (by decide)
  · rw [p.mem,sp]; exact hu.slots 0x103feff60 (by decide) (by decide)
  · rw [p.mem,sp]; exact hu.slots 0x103feff58 (by decide) (by decide)
  · rw [p.mem]; exact hu.slots 0x103feff50 (by decide) (by decide)

end JobChannel.HTTPS.Agent.ProcessResults
