import Harness.Proofs.ServiceHistoryFrame
import Harness.Proofs.ProcessTransportCursorLib

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP)

open ServiceElf.Transport (CertStep CertWalk CertCursor SafeReturn SafeEdge SiteAt certRecord)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {full : Bool} {pc : Nat} {rax rdx : Word}

structure CertSaving (c : Region) (s t : X86.State σ) (pc : Nat) (full : Bool) (k : Nat) : Prop
    extends Saving c s t pc full k where
  cert : CertWalk s t

theorem certBeginSave (h : Binary.Site c s pc) (st : Start s) : CertSaving c s s pc full 0 :=
  ⟨beginSave h st,.nil _⟩

theorem CertSaving.bp (h : CertSaving c s t pc full 1) (p : CertCursor c t u i)
    (eq : gpr u = setReg (gpr t) 5 (gpr t 4)) : CertSaving c s u i full 1 :=
  ⟨h.toSaving.bp p.toCursor eq,h.cert.join p.cert⟩

variable [Separate σ]

theorem CertSaving.push [StackModel σ] (h : CertSaving c s t pc full k) (pin : c.found image)
    (lt : k < 6) (val : gpr t (reg full k) = gpr s (reg full k))
    (j len : Nat) {raw : Bytes}
    (step : StepEffect (DataPushPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (pushR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (writes : StepExact (DataPushPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (pushR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take raw.length = raw)
    (dest : pcAt pc + BitVec.ofNat 64 len = pcAt j)
    (lo : pc < 0x4c6e := by decide)
    (edge : SafeEdge pc (pcAt j) := by decide)
    (rawPin : Slice image pc raw := by exact sectionAt (by decide +kernel))
    (site : SiteAt pc raw.length t (DataPushPre (pcAt pc)) := by transport_site) :
    ∃ u, CertSaving c s u j full (k+1) ∧ gpr u 5 = gpr t 5 := by
  have sp : pushAddr t = slotSP s (k+1) := by rw [pushAddr,h.sp]; rfl
  have room := h.saved.start.room
  have pos := room.slot (k+1) (by omega)
  unfold Space at room
  have ok : Writable (pushAddr t) 8 := .inr (by rw [sp]; omega)
  obtain ⟨u,p⟩ := h.toSite.pushReg (h.saved.live.write ok) j (reg full k) len step writes base bytes dest
  have e := certRecord h.toSite step writes ⟨h.rip,h.saved.live.write ok⟩ base bytes p.step
    (by rw [p.rip]; exact edge) lo rawPin site
  have d : Delta t.external u.external (Span (pushAddr t) 8) :=
    p.mem.symm ▸ storeDelta _ t _ ok
  have old := h.saved.later d (by omega) (by unfold Span; rw [sp]; intros; omega)
  refine ⟨u,⟨⟨⟨p.ready,p.rip,h.wide,old.live.code pin⟩,h.path.join (walk_one p.step),
    ⟨old.start,old.live,old.top,?_⟩,?_,p.sp.trans sp,?_⟩,h.cert.join (.one e)⟩,p.keep 5 (by decide)⟩
  · intro i hi
    by_cases e : i = k
    · subst i; rw [← sp,p.slot,val]
    exact old.values i (by omega)
  · exact (h.delta.widen (by unfold Spilled; intros; omega)).trans
      (d.widen (by unfold Span Spilled; rw [sp]; intros; omega))
  · intro r n m; rw [p.keep r (by simpa using n),h.keep r n m]

structure CertExit (c : Region) (s t : X86.State σ) (pc : Nat) (full : Bool) (k : Nat)
    (m : σ) (rax rdx : Word) : Prop extends Exit c s t pc full k m rax rdx where
  cert : CertWalk s t
  safe : SafeReturn (stackTop s)

omit [Separate σ] in
theorem CertExit.popStep (h : CertExit c s t pc full (k+1) m rax rdx)
    (lt : k < 6) (j len : Nat) {raw : Bytes}
    (step : StepEffect (DataPopPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (popR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (writes : StepExact (DataPopPre (pcAt pc)) (codeRange (pcAt pc) raw)
      (popR64Effect (σ := σ) (pcAt pc) len (reg full k)))
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take raw.length = raw)
    (dest : pcAt pc + BitVec.ofNat 64 len = pcAt j)
    (lo : pc < 0x4c6e := by decide)
    (edge : SafeEdge pc (pcAt j) := by decide)
    (rawPin : Slice image pc raw := by exact sectionAt (by decide +kernel))
    (site : SiteAt pc raw.length t (DataPopPre (pcAt pc)) := by transport_site) :
    ∃ u, CertExit c s u j full k m rax rdx ∧ CertStep t u := by
  have room := h.saved.start.room
  have pos := room.slot (k+1) (by omega)
  unfold Space at room
  have top : stackTop t = gpr s (reg full k) := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.mem,h.sp,h.saved.values _ (by omega)]
  have rd := h.saved.live.input t h.mem (stackPtr t) 8 (.inl (.inr (by rw [h.sp]; omega)))
  obtain ⟨u,ready,rip,p⟩ := h.toSite.popReg rd j (reg full k) len step writes base bytes dest
  have e := certRecord h.toSite step writes ⟨h.rip,rd⟩ base bytes p.step
    (by rw [rip]; exact edge) lo rawPin site
  obtain ⟨nz,nd⟩ := (show ∀ f : Bool, ∀ i : Fin 6, (0 : Reg) ≠ reg f i.val ∧
    (2 : Reg) ≠ reg f i.val by decide) full ⟨k,lt⟩
  refine ⟨u,⟨⟨⟨ready,rip,h.wide,CodeIn.of_external_eq p.mem h.text⟩,h.path.join (walk_one p.step),
    ⟨h.saved.start,h.saved.live,h.saved.top,fun i hi => h.saved.values i (by omega)⟩,
    p.mem.trans h.mem,?_,?_,(p.keep 0 (by simp; exact nz)).trans h.value,
    (p.keep 2 (by simp; exact nd)).trans h.size⟩,h.cert.join (.one e),h.safe⟩,e⟩
  · rw [p.rsp,h.sp,slotSP]; exact BitVec.sub_add_cancel _ _
  · intro r hr prev
    by_cases e : r = reg full k
    · rw [e]; exact p.set.trans top
    have ns := (show ∀ j ∈ preserved, j ≠ 4 by decide) r hr
    rw [p.keep r (by simp; exact ⟨ns,e⟩)]
    apply h.stable r hr
    intro i hi
    by_cases eq : i = k
    · exact eq.symm ▸ e
    exact prev i (by omega)

omit [Separate σ] in
theorem CertExit.leaveStep [StackModel σ] (h : CertExit c s t pc full 0 m rax rdx)
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take 1 = [0xc3])
    (lo : pc < 0x4c6e := by decide)
    (pin : Slice image pc [0xc3] := by exact sectionAt (by decide +kernel))
    (site : SiteAt pc 1 t (DataRetPre (pcAt pc)) := by transport_site) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ CertStep t u := by
  have sp : stackPtr t = stackPtr s := h.sp
  have top : stackTop t = stackTop s := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [h.mem,sp,h.saved.top]
  have room := h.saved.start.room
  unfold Space at room
  have rd := h.saved.live.input t h.mem (stackPtr t) 8 (.inl (.inr (by rw [sp]; omega)))
  obtain ⟨u,r⟩ := Binary.ret h.toSite rd (by rw [top]; exact h.saved.start.target) base bytes
  have e := certRecord h.toSite (ret_effect_step_data (pcAt pc)) (ret_effect_exact_data (pcAt pc))
    ⟨⟨h.rip,rd⟩,by rw [top]; exact h.saved.start.target⟩ base bytes r.step
    (by rw [r.rip,top]; exact h.safe.edge _) lo pin site
  refine ⟨u,⟨h.path.join (walk_one r.step),r.rip.trans top,r.ready,by rw [r.rsp,sp],
    ?_,(r.keep 0 (by decide)).trans h.value,(r.keep 2 (by decide)).trans h.size⟩,
    r.mem.trans h.mem,e⟩
  intro d hd
  have ns := (show ∀ j ∈ preserved, j ≠ 4 by decide) d hd
  rw [r.keep d (by simpa using ns),h.stable d hd (by intro _ hi; omega)]

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
