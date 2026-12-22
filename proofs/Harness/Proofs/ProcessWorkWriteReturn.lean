import Harness.Proofs.ProcessToolsFullResultOps
import Harness.Proofs.ProcessWorkWriteFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessWorkWrite.Full
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs
open ToolsElf (fullCode fullFound)
variable {s v t u : CPU} {i j k : Nat}

structure Back (s v t : CPU) (value : Word) : Prop where
  path : ToolsTrace.LocalPath fullCode v t
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  memory : Changed s.external t.external (Spills s 5)
  sp : stackPtr t = stackPtr s + 8
  fd : gpr t 3 = gpr s 3
  result : gpr t 0 = value

theorem empty (site : Binary.Site fullCode s 0x1030) (image : Loaded s.external)
    (room : ToolsShared.Room s) (len : gpr s 2 = 0)
    (bound : (stackTop s).toNat < memoryLimit Mem) (zero : ToolsTrace.needed (stackTop s) = 0) :
    ∃ t, Back s s t 0 := by
  obtain ⟨a,pa,ea,_,zf⟩ := pc1030 site.tracked
  obtain ⟨b,pb,eb⟩ := pc1033 pa
  have zeroLen : (gpr s 2 == 0) = true := beq_iff_eq.mpr len
  rw [zf,ite_eq_left zeroLen] at pb
  obtain ⟨c,pc,ec⟩ := pc110b pb
  obtain ⟨d,pd,ed⟩ := pc110e pc
  rw [BitVec.xor_self] at ec
  have sp : stackPtr d = stackPtr s := by change gpr d 4 = gpr s 4; rw [ed,ec,eb,ea]; rfl
  have top : stackTop d = stackTop s := by change memLoad d.external (stackPtr d) 64 = _; rw [pd.mem,sp]; rfl
  have live : Loaded d.external := by rw [pd.mem]; exact image
  have read : DataReadable d (stackPtr d) 8 := live.read (.inr (by
    rw [sp]
    exact ⟨Nat.le_trans (by decide) room.1,room.2⟩))
  obtain ⟨t,w⟩ := ToolsTrace.ret pd.toSite read (by rw [top]; exact bound) rfl rfl
  have ip := w.rip.trans top
  have inside : Member fullCode d := by rw [Member,pd.rip]; decide
  refine ⟨t,pd.route.join (.cons inside (w.trace (by rw [ip]; exact zero)) (.nil _)),
    w.ready,ip,by rw [w.mem,pd.mem]; exact .refl,by rw [w.rsp,sp],?_,?_⟩
  · rw [w.keep 3 (by decide),ed,ec,eb,ea]; rfl
  · rw [w.keep 0 (by decide),ed,ec]; rfl

private structure Popping (s v t : CPU) (pc k : Nat) : Prop where
  path : ToolsTrace.LocalPath fullCode v t
  site : Binary.Site fullCode t pc
  mem : t.external = v.external
  result : gpr t 8 = gpr v 8
  sp : stackPtr t = slotSP s k

private theorem pop {bs : Bytes} (h : Popping s v t i (k+1)) (d : Reg)
    (next len : Nat) (ne : d ≠ 8) (bound : k+1 ≤ 4)
    (step : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := Mem) (pcAt i) len d))
    (exactly : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := Mem) (pcAt i) len d))
    (base : pcAt fullCode.base + BitVec.ofNat 64 (i-fullCode.base) = pcAt i)
    (bytes : (fullCode.bytes.drop (i-fullCode.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt next)
    (image : Loaded v.external) (room : ToolsShared.Room s)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i next := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : ToolsTrace.operandAt i = .take := by kernel_rfl)
    (range : (pcAt fullCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt fullCode.base).toNat + fullCode.bytes.length := by decide) :
    ∃ u, Popping s v u next k ∧
      gpr u d = memLoad v.external (slotSP s (k+1)) 64 ∧ Keep t u [4,d] := by
  have mem : Loaded t.external := h.mem.symm ▸ image
  have ok : Area (stackPtr t) 8 := by
    have pos := room.sp (k+1) (by omega)
    unfold ToolsShared.Room at room
    rw [h.sp]
    exact .inr (by omega)
  obtain ⟨u,ready,ip,done⟩ := ToolsTrace.popReg h.site (mem.read ok) next d len step exactly base bytes dest raw flow access
  have live : Loaded u.external := done.mem.symm ▸ mem
  have inside : Member fullCode t := by rw [Member,h.site.rip]; exact range
  refine ⟨u,⟨h.path.join (.cons inside done.trace (.nil _)),⟨ready,ip,wide,live.code fullFound⟩,
    done.mem.trans h.mem,(done.keep 8 (by simp; exact Ne.symm ne)).trans h.result,?_⟩,?_,done.keep⟩
  · rw [done.rsp,h.sp,slotSP]
    exact BitVec.sub_add_cancel _ 8
  · rw [done.set]
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.mem,h.sp]

theorem finish (site : Binary.Site fullCode v 0x1115) (frame : Frame s v)
    (image : Loaded s.external) (bound : (stackTop s).toNat < memoryLimit Mem)
    (zero : ToolsTrace.needed (stackTop s) = 0) : ∃ t, Back s v t (gpr v 8) := by
  have live := frame.memory.live image
  obtain ⟨a,pa,ea⟩ := ProcessTools.Installer.Full.at1115 site.tracked
  have p0 : Popping s v a 0x1119 4 := ⟨pa.route,pa.toSite,pa.mem,
    by rw [ea]; rfl,by
      have rsp : stackPtr a = stackPtr v + 8 := by change gpr a 4 = _; rw [ea]; rfl
      rw [rsp,frame.sp,show slotSP s 5 = slotSP s 4 - 8 from rfl,BitVec.sub_add_cancel]⟩
  obtain ⟨b,p1,fd,_⟩ := pop p0 3 0x111a 1 (by decide) (by decide)
    (pop_r64_effect_step_data 0x100001119 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001119 0x5b (by decide)) rfl rfl rfl live frame.room
  obtain ⟨c,p2,_,k2⟩ := pop p1 14 0x111c 2 (by decide) (by decide)
    (pop_r64_rex_effect_step_data 0x10000111a 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000111a 0x41 0x5e (by decide) (by decide)) rfl rfl rfl live frame.room
  obtain ⟨d,p3,_,k3⟩ := pop p2 15 0x111e 2 (by decide) (by decide)
    (pop_r64_rex_effect_step_data 0x10000111c 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000111c 0x41 0x5f (by decide) (by decide)) rfl rfl rfl live frame.room
  obtain ⟨e,p4,_,k4⟩ := pop p3 5 0x111f 1 (by decide) (by decide)
    (pop_r64_effect_step_data 0x10000111e 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000111e 0x5d (by decide)) rfl rfl rfl live frame.room
  obtain ⟨f,pf,ef⟩ := ProcessTools.Installer.Full.at111f p4.site.tracked
  have sp : stackPtr f = stackPtr s := by change gpr f 4 = _; rw [ef]; exact p4.sp
  have mem := pf.mem.trans p4.mem
  have mf : Loaded f.external := by rw [mem]; exact live
  have hi := frame.room.2
  have top : stackTop f = stackTop s := by
    change memLoad f.external (stackPtr f) 64 = memLoad s.external (stackPtr s) 64
    rw [mem,sp]
    exact frame.memory.load _ _ (by omega) (by unfold Spills; intros; omega)
  have read : DataReadable f (stackPtr f) 8 := mf.read (.inr (by
    rw [sp]
    exact ⟨Nat.le_trans (by decide) frame.room.1,hi⟩))
  obtain ⟨t,w⟩ := ToolsTrace.ret pf.toSite read (by rw [top]; exact bound) rfl rfl
  have ip := w.rip.trans top
  have inside : Member fullCode f := by rw [Member,pf.rip]; decide
  refine ⟨t,(p4.path.join pf.route).join (.cons inside (w.trace (by rw [ip]; exact zero)) (.nil _)),
    w.ready,ip,by rw [w.mem,mem]; exact frame.memory,by rw [w.rsp,sp],?_,?_⟩
  · rw [w.keep 3 (by decide),ef]
    change gpr e 3 = _
    rw [k4 3 (by decide),k3 3 (by decide),k2 3 (by decide)]
    exact fd.trans frame.saved
  · rw [w.keep 0 (by decide),ef]
    exact p4.result

end JobChannel.HTTPS.Agent.ProcessWorkWrite.Full
