import Harness.Proofs.HighTextFrame
import Harness.Proofs.HighAdmitProtectedOps

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ToolsArgs (slotSP)
open ServiceElf.Transport (CertWalk ProtectedWalk SafeReturn SafeEdge SiteAt)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {m : σ} {c : Region}
  {full : Bool} {pc i k : Nat} {rax rdx : Word}

structure ProtectedSaving (c : Region) (s t : X86.State σ) (pc : Nat) (full : Bool) (k : Nat) : Prop
    extends Saving c s t pc full k where
  guard : ProtectedWalk s t

theorem protectedBeginSave (h : Binary.Site c s pc) (st : Start s) :
    ProtectedSaving c s s pc full 0 :=
  ⟨beginSave h st,.nil _⟩

theorem ProtectedSaving.bp (h : ProtectedSaving c s t pc full 1) (p : PrivateCursor c t u i)
    (eq : gpr u = setReg (gpr t) 5 (gpr t 4)) : ProtectedSaving c s u i full 1 :=
  ⟨h.toSaving.bp p.toCursor eq,h.guard.join p.secure⟩

theorem ProtectedSaving.push [Separate σ] [StackModel σ]
    (h : ProtectedSaving c s t pc full k) (pin : c.found image)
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
    (site : SiteAt pc raw.length t (DataPushPre (pcAt pc)) := by transport_site)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedSaving c s u j full (k+1) ∧ gpr u 5 = gpr t 5 := by
  have sp : pushAddr t = slotSP s (k+1) := by rw [pushAddr,h.sp]; rfl
  have room := h.saved.start.room
  have pos := room.slot (k+1) (by omega)
  have before := room.slot k (by omega)
  unfold Space at room
  have rt : Space t 8 := by unfold Space; rw [h.sp]; omega
  have ok : Writable (pushAddr t) 8 := .inr (by rw [sp]; omega)
  obtain ⟨u,p⟩ := certPushReg h.toSite (h.saved.live.write ok) j (reg full k) len
    step writes base bytes dest lo edge rawPin site
  have d : Delta t.external u.external (Span (pushAddr t) 8) :=
    p.mem.symm ▸ storeDelta _ t _ ok
  have old := h.saved.later d (by omega) (by unfold Span; rw [sp]; intros; omega)
  refine ⟨u,⟨⟨⟨p.ready,p.rip,h.wide,old.live.code pin⟩,h.path.join (walk_one p.step),
    ⟨old.start,old.live,old.top,?_⟩,?_,p.sp.trans sp,?_⟩,h.guard.join (p.secure rt (by decide) away)⟩,
    p.keep 5 (by decide)⟩
  · intro i hi
    by_cases e : i = k
    · subst i; rw [← sp,p.slot,val]
    exact old.values i (by omega)
  · exact (h.delta.widen (by unfold Spilled; intros; omega)).trans
      (d.widen (by unfold Span Spilled; rw [sp]; intros; omega))
  · intro r n m; rw [p.keep r (by simpa using n),h.keep r n m]

structure ProtectedExit (c : Region) (s t : X86.State σ) (pc : Nat) (full : Bool) (k : Nat)
    (m : σ) (rax rdx : Word) : Prop extends Exit c s t pc full k m rax rdx where
  guard : ProtectedWalk s t
  safe : SafeReturn (stackTop s)

theorem ProtectedExit.toCertExit (h : ProtectedExit c s t pc full k m rax rdx) :
    CertExit c s t pc full k m rax rdx := ⟨h.toExit,h.guard.walk,h.safe⟩

theorem ProtectedExit.pop (h : ProtectedExit c s t pc full (k+1) m rax rdx)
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
    (site : SiteAt pc raw.length t (DataPopPre (pcAt pc)) := by transport_site)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedExit c s u j full k m rax rdx := by
  obtain ⟨u,p,e⟩ := h.toCertExit.popStep lt j len step writes base bytes dest lo edge rawPin site
  exact ⟨u,p.toExit,
    h.guard.join (.one e (privateStill (p.mem.trans h.mem.symm)) (away.target p.rip)),h.safe⟩

theorem ProtectedExit.leaveBoth [StackModel σ] (h : ProtectedExit c s t pc full 0 m rax rdx)
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take 1 = [0xc3])
    (lo : pc < 0x4c6e := by decide)
    (pin : Slice image pc [0xc3] := by exact sectionAt (by decide +kernel))
    (site : SiteAt pc 1 t (DataRetPre (pcAt pc)) := by transport_site) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ CertWalk s u ∧
      (PrivatePC (stackTop s) → ProtectedWalk s u) := by
  obtain ⟨u,back,mem,e⟩ := h.toCertExit.leaveStep base bytes lo pin site
  exact ⟨u,back,mem,h.guard.walk.join (.one e),
    fun away => h.guard.join (.one e (privateStill (mem.trans h.mem.symm)) (away.target back.rip))⟩

theorem ProtectedExit.leave [StackModel σ] (h : ProtectedExit c s t pc full 0 m rax rdx)
    (base : pcAt c.base + BitVec.ofNat 64 (pc-c.base) = pcAt pc)
    (bytes : (c.bytes.drop (pc-c.base)).take 1 = [0xc3])
    (away : PrivatePC (stackTop s))
    (lo : pc < 0x4c6e := by decide)
    (pin : Slice image pc [0xc3] := by exact sectionAt (by decide +kernel))
    (site : SiteAt pc 1 t (DataRetPre (pcAt pc)) := by transport_site) :
    ∃ u, Back s u rax rdx ∧ u.external = m ∧ ProtectedWalk s u := by
  obtain ⟨u,back,mem,_,held⟩ := h.leaveBoth base bytes lo pin site
  exact ⟨u,back,mem,held away⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
