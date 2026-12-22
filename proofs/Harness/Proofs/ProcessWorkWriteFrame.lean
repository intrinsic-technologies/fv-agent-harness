import Harness.Proofs.ProcessToolsFullOps
import Harness.Proofs.ProcessWorkWriteFullSites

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

variable {s t u : CPU} {i j k : Nat}

private structure Stacked (s t : CPU) (pc k : Nat) : Prop where
  site : Binary.Site fullCode t pc
  path : ToolsTrace.LocalPath fullCode s t
  image : Loaded t.external
  memory : Changed s.external t.external (Spills s 5)
  sp : stackPtr t = slotSP s k
  args : Keep s t [4,5]

private theorem Stacked.push (h : Stacked s t i k) (room : ToolsShared.Room s)
    (bound : k < 5) (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := Mem) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := Mem) (pcAt i) len d))
    (base : pcAt fullCode.base + BitVec.ofNat 64 (i-fullCode.base) = pcAt i)
    (bytes : (fullCode.bytes.drop (i-fullCode.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (range : (pcAt fullCode.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt fullCode.base).toNat + fullCode.bytes.length := by decide)
    (raw : ToolsTrace.EncodingAt i bs := by unfold ToolsTrace.EncodingAt; kernel_rfl)
    (flow : ToolsTrace.Flows i j := by unfold ToolsTrace.Flows ToolsTrace.Enough; kernel_rfl)
    (access : ToolsTrace.operandAt i = .save := by kernel_rfl) :
    ∃ u, Stacked s u j (k+1) ∧ memLoad u.external (slotSP s (k+1)) 64 = gpr t d ∧
      Changed t.external u.external (SpanAt (slotSP s (k+1)) 8) := by
  have addr : pushAddr t = slotSP s (k+1) := by rw [pushAddr,h.sp,slotSP]
  have pos := room.sp (k+1) (by omega)
  unfold ToolsShared.Room at room
  have write : DataWritable t (pushAddr t) 8 := h.image.write (.inr (by rw [addr]; omega))
  obtain ⟨u,w⟩ := ToolsTrace.pushReg h.site write j d len run exactly base bytes dest raw flow access
  have changed : Changed t.external u.external (SpanAt (slotSP s (k+1)) 8) := by
    rw [w.mem,addr]
    exact change _ _ _ (by omega)
  have image := changed.live h.image
  refine ⟨u,⟨⟨w.ready,w.rip,wide,image.code fullFound⟩,
    h.path.join (.cons (by rw [Member,h.site.rip]; exact range) w.trace (.nil _)),image,
    h.memory.trans (changed.widen ?_),w.sp.trans addr,?_⟩,
    by rw [← addr]; exact w.slot,changed⟩
  · unfold SpanAt Spills
    intros
    omega
  · intro d nd
    exact (w.keep d (fun eq => nd (List.mem_append_left [5] eq))).trans (h.args d nd)

structure Frame (s t : CPU) : Prop where
  room : ToolsShared.Room s
  memory : Changed s.external t.external (Spills s 5)
  sp : stackPtr t = slotSP s 5
  saved : memLoad t.external (slotSP s 4) 64 = gpr s 3

theorem Frame.move (h : Frame s t) (mem : Changed t.external u.external (fun _ => False))
    (eq : stackPtr u = stackPtr t) : Frame s u := by
  have pos := h.room.sp 4 (by decide)
  have hi := h.room.2
  exact ⟨h.room,h.memory.trans (mem.widen (fun _ => False.elim)),eq.trans h.sp,
    (mem.load (slotSP s 4) 64 (by omega) (fun _ _ _ => id)).trans h.saved⟩

theorem Frame.same (h : Frame s t) (mem : u.external = t.external)
    (eq : stackPtr u = stackPtr t) : Frame s u :=
  h.move (by rw [mem]; exact .refl) eq

theorem enter (site : Binary.Site fullCode s 0x1030) (image : Loaded s.external)
    (room : ToolsShared.Room s) (nonempty : gpr s 2 ≠ 0) :
    ∃ t, ToolsTrace.LocalPath fullCode s t ∧ Binary.Site fullCode t 0x1060 ∧ Frame s t ∧
      gpr t 3 = gpr s 7 ∧ gpr t 10 = gpr s 6 ∧ gpr t 9 = gpr s 2 ∧ gpr t 8 = 0 := by
  obtain ⟨a,pa,ea,_,zf⟩ := pc1030 site.tracked
  obtain ⟨b,pb,eb⟩ := pc1033 pa
  rw [zf,beq_eq_false_iff_ne.mpr nonempty,ite_eq_right (by decide : false ≠ true)] at pb
  have h0 : Stacked s b 0x1039 0 :=
    ⟨pb.toSite,pb.route,by rw [pb.mem]; exact image,by rw [pb.mem]; exact .refl,
      by change gpr b 4 = _; rw [eb,ea]; rfl,fun d _ => by rw [eb,ea]⟩
  obtain ⟨c,h1,_⟩ := h0.push room (by decide) 0x103a 5 1
    (push_r64_effect_step_data 0x100001039 0x55 (by decide))
    (push_r64_effect_exact_data 0x100001039 0x55 (by decide)) rfl rfl rfl
  obtain ⟨d,pd,ed⟩ := pc103a h1.site.tracked
  have hd : Stacked s d 0x103d 1 :=
    ⟨pd.toSite,h1.path.join pd.route,by rw [pd.mem]; exact h1.image,
      by rw [pd.mem]; exact h1.memory,by change gpr d 4 = _; rw [ed]; exact h1.sp,by
        intro j nj
        have ne : j ≠ 5 := fun eq => nj (by simp [eq])
        rw [ed,setReg,ite_eq_right ne]
        exact h1.args j nj⟩
  obtain ⟨e,h2,_⟩ := hd.push room (by decide) 0x103f 15 2
    (push_r64_rex_effect_step_data 0x10000103d 0x41 0x57 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000103d 0x41 0x57 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨f,h3,_⟩ := h2.push room (by decide) 0x1041 14 2
    (push_r64_rex_effect_step_data 0x10000103f 0x41 0x56 (by decide) (by decide))
    (push_r64_rex_effect_exact_data 0x10000103f 0x41 0x56 (by decide) (by decide)) rfl rfl rfl
  obtain ⟨g,h4,saved,_⟩ := h3.push room (by decide) 0x1042 3 1
    (push_r64_effect_step_data 0x100001041 0x53 (by decide))
    (push_r64_effect_exact_data 0x100001041 0x53 (by decide)) rfl rfl rfl
  obtain ⟨v,h5,_,last⟩ := h4.push room (by decide) 0x1043 0 1
    (push_r64_effect_step_data 0x100001042 0x50 (by decide))
    (push_r64_effect_exact_data 0x100001042 0x50 (by decide)) rfl rfl rfl
  have pos := room.sp 4 (by decide)
  change Changed g.external v.external (SpanAt (slotSP s 5) 8) at last
  have below := room.sp 5 (by decide)
  have lo := room.1
  have hi := room.2
  have frame : Frame s v := ⟨room,h5.memory,h5.sp,
    (last.load (slotSP s 4) 64 (by omega) (by unfold SpanAt; intros; omega)).trans
      (saved.trans (h3.args 3 (by decide)))⟩
  obtain ⟨t,pt,len,base,desc,start,_,keep⟩ := ProcessTools.Installer.Full.setupRegs h5.site
  exact ⟨t,h5.path.join pt.route,pt.toSite,frame.same pt.mem (keep 4 (by decide)),
    desc.trans (h5.args 7 (by decide)),base.trans (h5.args 6 (by decide)),
    len.trans (h5.args 2 (by decide)),start⟩

end JobChannel.HTTPS.Agent.ProcessWorkWrite.Full
