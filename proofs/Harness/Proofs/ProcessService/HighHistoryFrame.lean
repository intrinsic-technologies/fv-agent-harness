import Harness.Proofs.ProcessTransportCursorLib
import Harness.Proofs.ServiceDecodeHistoryOps

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (ReturnLayout SavedLayout slotSP savedIndex savedMemory)
open Transport

variable [zone : SiteScope]
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ} {after : σ} {verdict : Word} {c : Region} {i j k : Nat}

structure Saving (c : Region) (s t : X86.State σ) (pc k : Nat) : Prop
    extends ToolsArgs.Saving c s t pc k where
  cert : CertWalk s t

theorem Saving.start (h : Binary.Site c s i) : Saving c s s i 0 :=
  ⟨⟨h,.nil _,rfl,rfl,fun _ _ _ => rfl⟩,.nil _⟩

theorem Saving.setBP (h : Saving c s t i 1) (p : CertCursor c t u j)
    (eq : gpr u = setReg (gpr t) 5 (gpr t 4)) : Saving c s u j 1 :=
  ⟨h.toSaving.setBP p.toCursor eq,h.cert.join p.cert⟩

variable [DataModel σ]

theorem Saving.pushSlot (layout : SavedLayout c s) (h : Saving c s t i k)
    (lt : k < 6) (reg : gpr t (savedIndex k) = gpr s (savedIndex k))
    (j len : Nat) {bs : Bytes}
    (step : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (writes : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length t (DataPushPre (pcAt i)) := by transport_site) :
    ∃ u, Saving c s u j (k+1) ∧ gpr u 5 = gpr t 5 := by
  have ptr : pushAddr t = slotSP s (k+1) := by rw [pushAddr,h.sp,slotSP]
  have room : DataWritable t (pushAddr t) 8 := by rw [ptr]; exact layout.room k lt t h.mem
  obtain ⟨u,w⟩ := h.toSite.pushReg room j (savedIndex k) len step writes base bytes dest
  have mem : u.external = savedMemory s (k+1) := by rw [w.mem,ptr,reg,h.mem,savedMemory]
  have edge := certRecord h.toSite step writes ⟨h.rip,room⟩ base bytes w.step
    (by rw [w.rip]; exact safe) lo pin site
  refine ⟨u,⟨⟨⟨w.ready,w.rip,h.wide,layout.code _ lt u mem⟩,
    h.path.join (.cons (by rw [Member,h.rip]; exact range) w.step (.nil _)),mem,w.sp.trans ptr,?_⟩,
    h.cert.join (.one edge)⟩,w.keep 5 (by decide)⟩
  intro r h4 h5
  exact (w.keep r (by simpa using h4)).trans (h.keep r h4 h5)

structure Exiting (c : Region) (s t : X86.State σ) (pc k : Nat) (after : σ) (verdict : Word) :
    Prop extends Decode.Exiting c s t pc k after verdict where
  cert : CertWalk s t

omit zone [Bindings] in
private theorem savedRegs : ∀ k : Fin 6, savedIndex k.val ≠ 0 ∧ savedIndex k.val ≠ 4 ∧
    ∀ j : Fin 6, k.val < j.val → savedIndex j.val ≠ savedIndex k.val := by decide

theorem Exiting.popSlot (layout : ReturnLayout s after) (h : Exiting c s t i (k+1) after verdict)
    (lt : k < 6) (j len : Nat) {bs : Bytes}
    (step : StepEffect (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (writes : StepExact (DataPopPre (pcAt i)) (codeRange (pcAt i) bs)
      (popR64Effect (σ := σ) (pcAt i) len (savedIndex k)))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length t (DataPopPre (pcAt i)) := by transport_site) :
    ∃ u, Exiting c s u j k after verdict := by
  obtain ⟨slot,val⟩ := layout.read k lt t h.mem
  have top : stackTop t = gpr s (savedIndex k) := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.sp,val]
  have read : DataReadable t (stackPtr t) 8 := by rw [h.sp]; exact slot
  obtain ⟨u,ready,rip,pop⟩ := h.toSite.popReg read j (savedIndex k) len step writes base bytes dest
  have edge := certRecord h.toSite step writes ⟨h.rip,read⟩ base bytes pop.step
    (by rw [rip]; exact safe) lo pin site
  have path := h.cert.join (.one edge)
  refine ⟨u,⟨⟨ready,rip,h.wide,CodeIn.of_external_eq pop.mem h.text⟩,
    path.forget,pop.mem.trans h.mem,?_,?_,?_⟩,path⟩
  · rw [pop.rsp,h.sp,slotSP]
    exact BitVec.sub_add_cancel _ _
  · intro n low hi
    by_cases eq : k = n
    · subst n; exact pop.set.trans top
    have ne : savedIndex n ≠ savedIndex k :=
      (savedRegs ⟨k,lt⟩).2.2 ⟨n,hi⟩ (by dsimp; omega)
    have sp : savedIndex n ≠ 4 := (savedRegs ⟨n,hi⟩).2.1
    exact (pop.keep _ (by simp; exact ⟨sp,ne⟩)).trans (h.saved _ (by omega) hi)
  · have nz : (0 : Reg) ≠ savedIndex k := Ne.symm (savedRegs ⟨k,lt⟩).1
    exact (pop.keep 0 (by simp; exact nz)).trans h.value

variable [StackModel σ]

theorem Exiting.leave (layout : ReturnLayout s after)
    (h : Exiting c s t i 0 after verdict)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take 1 = [0xc3])
    (safe : SafeReturn (stackTop s))
    (lo : i < 0x4c6e := by decide)
    (pin : Slice image i [0xc3] := by exact sectionAt (by decide +kernel))
    (site : SiteAt i 1 t (DataRetPre (pcAt i)) := by transport_site) :
    ∃ u, Back s u after verdict ∧ CertWalk s u := by
  obtain ⟨slot,val⟩ := layout.top t h.mem
  have sp : stackPtr t = stackPtr s := h.sp
  have top : stackTop t = stackTop s := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [sp,val]
  have read : DataReadable t (stackPtr t) 8 := by rw [sp]; exact slot
  have bound : (stackTop t).toNat < memoryLimit σ := by rw [top]; exact layout.target
  obtain ⟨u,r⟩ := ret h.toSite read bound base bytes
  have edge := certRecord h.toSite (ret_effect_step_data (pcAt i)) (ret_effect_exact_data (pcAt i))
    ⟨⟨h.rip,read⟩,bound⟩ base bytes r.step (by rw [r.rip,top]; exact safe.edge i) lo pin site
  have path := h.cert.join (.one edge)
  refine ⟨u,⟨path.forget,r.rip.trans top,r.ready,by rw [r.rsp,sp],r.mem.trans h.mem,?_,
    (r.keep 0 (by decide)).trans h.value⟩,path⟩
  intro d hd
  have all : ∀ x ∈ preserved, x ≠ 4 ∧ ∃ i : Fin 6, savedIndex i.val = x := by decide
  obtain ⟨h4,l,eq⟩ := all d hd
  rw [r.keep d (by simpa using h4),← eq,h.saved _ (Nat.zero_le _) l.isLt]

theorem direct (p : Binary.Site c s i) (room : DataWritable s (pushAddr s) 8)
    (dest ret : Nat) (disp : BitVec 32)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take (encodeCallRel32 disp).length = encodeCallRel32 disp)
    (target : branchTarget (pcAt i) 5 (disp.signExtend 64) = pcAt dest)
    (addr : pcAt i + 5 = pcAt ret) (limit : (pcAt dest).toNat < 0x100100000)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt dest) := by decide)
    (pin : Slice image i (encodeCallRel32 disp) := by exact sectionAt (by decide +kernel))
    (site : SiteAt i (encodeCallRel32 disp).length s (DataPushPre (pcAt i)) := by transport_site) :
    ∃ t, Pushed s t dest (pcAt ret) ∧ CertStep s t := by
  obtain ⟨t,w⟩ := p.direct room dest ret disp base bytes target addr limit
  have low := Nat.lt_of_lt_of_le (target.symm ▸ limit) p.wide
  exact ⟨t,w,certRecord p (call_rel32_effect_step_data (pcAt i) disp low)
    (call_rel32_effect_exact_data (pcAt i) disp low) ⟨p.rip,room⟩ base bytes w.step
    (by rw [w.rip]; exact safe) lo pin site⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked
